//! Type inference and lowering of rule bodies to IR nodes.
//!
//! Integer expressions are kept as exact linear forms `(pos - neg + k) / den` until a
//! comparison, which moves everything to non-negative sides: `(P - N + k) / d <= 0` with
//! `d > 0` is `P + max(k, 0) <= N + max(-k, 0)`. So division by a constant and subtraction
//! compile to cross-multiplication and to a term on the other side, and the circuit never
//! holds a fraction or a negative number.
//!
//! Definedness follows OPA. A reference to an input field the handler left out, or to a state
//! table key that holds nothing, is undefined, and so is every expression that reads one; a
//! statement holds only when its expression is defined and true. OPA evaluates the operands of
//! a built-in call (every operator but `==`) and the keys of a reference before the statement
//! they are in, so under `not` their definedness is checked outside the negation:
//! `not input.request.m > 1` fails when `m` is missing, while `not input.request.m == 1` holds.

use std::collections::HashMap;

use zkopa_ir::{Builder, FieldType, Node, NodeId, Policy, Schema};

use crate::lex::{Magnitude, Number, Span};
use crate::parse::{ArithOp, CmpOp, Expr, ExprKind, Literal, Query};
use crate::{Decision, Error, Kind, at, construct, path, unsupported};

/// `(pos - neg + k) / den`, where `pos` and `neg` are sums of non-negative terms (`None` is 0)
/// and `den > 0`.
#[derive(Clone, Copy)]
struct Num {
    pos: Option<NodeId>,
    neg: Option<NodeId>,
    k: i128,
    den: u64,
}

impl Num {
    fn term(node: NodeId) -> Self {
        Num {
            pos: Some(node),
            neg: None,
            k: 0,
            den: 1,
        }
    }

    fn constant(k: i128) -> Self {
        Num {
            pos: None,
            neg: None,
            k,
            den: 1,
        }
    }

    fn is_constant(self) -> bool {
        self.pos.is_none() && self.neg.is_none()
    }

    fn negate(self) -> Self {
        Num {
            pos: self.neg,
            neg: self.pos,
            k: -self.k,
            den: self.den,
        }
    }
}

#[derive(Clone)]
enum Val {
    Num(Num),
    Bool(NodeId),
    Bytes(NodeId),
    /// A public input field, typed by its use.
    Field(String),
}

impl Val {
    fn describe(&self) -> &'static str {
        match self {
            Val::Num(_) => "a number",
            Val::Bool(_) => "a boolean",
            Val::Bytes(_) => "a string",
            Val::Field(_) => "an untyped field",
        }
    }
}

/// When a value is defined, as two boolean nodes; `None` is always.
#[derive(Clone, Copy, Default)]
struct Def {
    /// Checked outside a `not`: the operands of built-in calls and the keys of references.
    outer: Option<NodeId>,
    /// Checked inside a `not`: a reference that is the statement, or an operand of `==`.
    inner: Option<NodeId>,
}

#[derive(Clone)]
struct Term {
    val: Val,
    def: Def,
    /// A reference into `input` or `data`, which OPA does not type: comparing one with a value
    /// of another type is false, where comparing two typed values of different types is a type
    /// error.
    reference: bool,
}

impl Term {
    fn new(val: Val) -> Self {
        Term {
            val,
            def: Def::default(),
            reference: false,
        }
    }
}

/// The built-in function behind each operator. OPA rejects a module that uses an operator and
/// has a rule with the name of its built-in.
fn builtin_of_arith(op: ArithOp) -> &'static str {
    match op {
        ArithOp::Add => "plus",
        ArithOp::Sub => "minus",
        ArithOp::Mul => "mul",
        ArithOp::Div => "div",
        ArithOp::Mod => "rem",
    }
}

fn builtin_of_cmp(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Lt => "lt",
        CmpOp::Le => "lte",
        CmpOp::Gt => "gt",
        CmpOp::Ge => "gte",
        CmpOp::Eq => "equal",
        CmpOp::Ne => "neq",
    }
}

pub(crate) struct Lower<'a> {
    b: Builder,
    schema: &'a Schema,
    /// Every rule of the module, so a body can use another rule as a condition.
    decisions: &'a [Decision<'a>],
    /// Field types inferred so far across the whole module.
    types: &'a mut HashMap<String, FieldType>,
    /// The first use of a field in this pass whose type is not known yet.
    unresolved: &'a mut Option<Error>,
    /// The local variables of the body being lowered, bound by `name := value`.
    locals: HashMap<String, Term>,
    /// Rules already lowered into this policy, so each is constrained once.
    lowered: HashMap<String, NodeId>,
    /// The rules being lowered, innermost last, to reject a rule that uses itself.
    stack: Vec<String>,
}

impl<'a> Lower<'a> {
    pub fn new(
        schema: &'a Schema,
        decisions: &'a [Decision<'a>],
        types: &'a mut HashMap<String, FieldType>,
        unresolved: &'a mut Option<Error>,
    ) -> Self {
        Lower {
            b: Builder::new(schema),
            schema,
            decisions,
            types,
            unresolved,
            locals: HashMap::new(),
            lowered: HashMap::new(),
            stack: Vec::new(),
        }
    }

    pub fn finish(self, path: String, root: NodeId, span: Span) -> Result<Policy, Error> {
        self.b
            .finish(path, root)
            .map(|policy| policy.optimize())
            .map_err(|e| at(span, Kind::Ir(e)))
    }

    pub fn decision(&mut self, decision: &Decision<'_>) -> Result<NodeId, Error> {
        if let Some(&node) = self.lowered.get(decision.name) {
            return Ok(node);
        }
        if self.stack.iter().any(|name| name == decision.name) {
            return Err(at(decision.span, Kind::Recursion(decision.name.into())));
        }
        self.stack.push(decision.name.into());
        // A rule used inside a body is lowered with its own variables.
        let outer = std::mem::take(&mut self.locals);
        let node = self.alternatives(decision);
        self.locals = outer;
        self.stack.pop();
        let node = node?;
        self.lowered.insert(decision.name.into(), node);
        Ok(node)
    }

    fn alternatives(&mut self, decision: &Decision<'_>) -> Result<NodeId, Error> {
        let always = decision
            .always
            .then(|| self.push(Node::Bool(true), decision.span))
            .transpose()?;
        let root = decision.bodies.iter().try_fold(always, |root, query| {
            let body = self.query(query)?;
            self.join(Node::Or, root, Some(body), query.span)
        })?;
        root.map_or_else(|| self.push(Node::Bool(false), decision.span), Ok)
    }

    fn query(&mut self, query: &Query<'_>) -> Result<NodeId, Error> {
        // Variables are local to one body.
        self.locals.clear();
        // Fields bound to a variable: the assignment needs them defined, which can be checked
        // only once a use has typed them.
        let mut bound = Vec::new();
        let mut all = None;
        for stmt in &query.stmts {
            if let Some(with) = stmt.with {
                return Err(unsupported(with, "`with`"));
            }
            let node = match &stmt.literal {
                Literal::Expr(Expr {
                    kind: ExprKind::Assign(name, value),
                    span,
                    ..
                }) => {
                    self.operator("assign", *span)?;
                    if self.locals.contains_key(*name) {
                        return Err(at(*span, Kind::Reassigned((*name).into())));
                    }
                    let term = self.value(value)?;
                    if let Val::Field(field) = &term.val {
                        bound.push((field.clone(), *span));
                    }
                    // The assignment holds only when its value is defined, so later uses of
                    // the variable need no check.
                    let defined = self.all(term.def, *span)?;
                    let term = Term {
                        def: Def::default(),
                        ..term
                    };
                    self.locals.insert((*name).into(), term);
                    defined
                }
                Literal::Expr(expr) => {
                    let (node, def) = self.condition(expr)?;
                    let held = self.join(Node::And, def.inner, Some(node), stmt.span)?;
                    self.join(Node::And, def.outer, held, stmt.span)?
                }
                Literal::Not { span, expr } => {
                    let (node, def) = self.condition(expr)?;
                    let held = self.join(Node::And, def.inner, Some(node), *span)?;
                    let held = held.expect("`join` keeps a present operand");
                    let negated = self.push(Node::Not(held), *span)?;
                    self.join(Node::And, def.outer, Some(negated), *span)?
                }
                Literal::Unsupported { span, construct } => {
                    return Err(unsupported(*span, *construct));
                }
            };
            all = self.join(Node::And, all, node, stmt.span)?;
        }
        for (name, span) in bound {
            match self.types.get(&name).copied() {
                Some(ty) => {
                    let field = self.field(name, ty, span)?;
                    let defined = self.push(Node::Defined(field), span)?;
                    all = self.join(Node::And, all, Some(defined), span)?;
                }
                None => {
                    self.unresolved
                        .get_or_insert(at(span, Kind::UnknownType(name)));
                }
            }
        }
        all.map_or_else(|| self.push(Node::Bool(true), query.span), Ok)
    }

    /// A boolean expression, and when it is defined.
    fn condition(&mut self, expr: &Expr<'_>) -> Result<(NodeId, Def), Error> {
        match &expr.kind {
            ExprKind::Compare(op, lhs, rhs) => self.compare(expr.span, *op, lhs, rhs),
            ExprKind::In(value, collection) => self.membership(expr.span, value, collection),
            _ => {
                let term = self.value(expr)?;
                let term = self.resolve(term, FieldType::Bool, expr.span)?;
                match term.val {
                    Val::Bool(node) => Ok((node, term.def)),
                    other => Err(at(
                        expr.span,
                        Kind::Type {
                            expected: "a boolean",
                            found: other.describe(),
                        },
                    )),
                }
            }
        }
    }

    /// Fails when a rule of the module has the name of the built-in behind an operator, as OPA
    /// does.
    fn operator(&self, builtin: &str, span: Span) -> Result<(), Error> {
        if self.decisions.iter().any(|d| d.name == builtin) {
            return Err(at(span, Kind::Shadowed(builtin.into())));
        }
        Ok(())
    }

    /// `value in {…}` or `value in […]`. A collection of integer constants is one membership
    /// gadget; any other is an `or` of equalities. `in` is a built-in, so the definedness of
    /// every operand is checked outside a `not`.
    fn membership(
        &mut self,
        span: Span,
        value: &Expr<'_>,
        collection: &Expr<'_>,
    ) -> Result<(NodeId, Def), Error> {
        let (ExprKind::Set(exprs) | ExprKind::Array(exprs)) = &collection.kind else {
            return Err(unsupported(
                collection.span,
                "`in` anything but a set or array literal",
            ));
        };
        let value = self.value(value)?;
        let value = self.hoisted(value, span)?;
        let mut def = value.def;
        let mut items = Vec::with_capacity(exprs.len());
        for expr in exprs {
            let item = self.value(expr)?;
            let item = self.hoisted(item, expr.span)?;
            def = self.both(def, item.def, span)?;
            items.push(item);
        }
        let value_type = self.type_of(&value.val);
        let mut item_types: Vec<FieldType> = items
            .iter()
            .filter_map(|item| self.type_of(&item.val))
            .collect();
        item_types.sort_unstable_by_key(|ty| *ty as u8);
        item_types.dedup();
        if let (Val::Field(name), None, [_, _, ..]) = (&value.val, value_type, &item_types[..]) {
            // An untyped field among items of several types has no one type to take.
            self.unresolved
                .get_or_insert(at(span, Kind::UnknownType(name.clone())));
            return Ok((self.push(Node::Bool(true), span)?, def));
        }

        let numbers = exprs
            .iter()
            .map(|expr| match expr.kind {
                ExprKind::Number(number) => integer(number, expr.span).map(Some),
                _ => Ok(None),
            })
            .collect::<Result<Option<Vec<_>>, _>>()?;
        if let Some(numbers) = numbers
            && matches!(value_type, None | Some(FieldType::U64))
        {
            let (num, value_def) = self.num_of(value, span)?;
            let value_def = self.hoist(value_def, span)?;
            let def = self.both(def, value_def, span)?;
            let node = self.integer(num, span)?;
            // The value is a non-negative integer, so it equals no negative item.
            let set = numbers
                .into_iter()
                .filter_map(|n| u64::try_from(n).ok())
                .collect();
            let set = self.b.set(set).map_err(|e| at(span, Kind::Ir(e)))?;
            return Ok((self.push(Node::In(node, set), span)?, def));
        }

        let mut any = None;
        let mut type_errors = 0;
        for item in &items {
            if let (Some(x), Some(y)) = (self.type_of(&value.val), self.type_of(&item.val))
                && x != y
            {
                type_errors += usize::from(!(value.reference || item.reference));
                continue;
            }
            let (eq, eq_def) = self.equal(span, value.clone(), item.clone())?;
            let eq_def = self.hoist(eq_def, span)?;
            def = self.both(def, eq_def, span)?;
            any = self.join(Node::Or, any, Some(eq), span)?;
        }
        if let Some(first) = items.first()
            && type_errors == items.len()
        {
            return Err(at(
                span,
                Kind::Type {
                    expected: value.val.describe(),
                    found: first.val.describe(),
                },
            ));
        }
        let node = any.map_or_else(|| self.push(Node::Bool(false), span), Ok)?;
        Ok((node, def))
    }

    fn compare(
        &mut self,
        span: Span,
        op: CmpOp,
        lhs: &Expr<'_>,
        rhs: &Expr<'_>,
    ) -> Result<(NodeId, Def), Error> {
        self.operator(builtin_of_cmp(op), span)?;
        match op {
            // Unification: its operands are evaluated where the statement is.
            CmpOp::Eq => {
                let a = self.value(lhs)?;
                let b = self.value(rhs)?;
                self.equal(span, a, b)
            }
            // `neq` is a built-in: its operands are evaluated before the statement.
            CmpOp::Ne => {
                let a = self.value(lhs)?;
                let a = self.hoisted(a, lhs.span)?;
                let b = self.value(rhs)?;
                let b = self.hoisted(b, rhs.span)?;
                let (eq, def) = self.equal(span, a, b)?;
                let def = self.hoist(def, span)?;
                Ok((self.push(Node::Not(eq), span)?, def))
            }
            CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge => {
                let (a, da) = self.operand(lhs)?;
                let (b, db) = self.operand(rhs)?;
                let def = self.both(da, db, span)?;
                let (l, r) = self.sides(a, b, span)?;
                let node = match op {
                    CmpOp::Lt => Node::Lt(l, r),
                    CmpOp::Le => Node::Le(l, r),
                    CmpOp::Gt => Node::Lt(r, l),
                    _ => Node::Le(r, l),
                };
                Ok((self.push(node, span)?, def))
            }
        }
    }

    /// `a == b`. Values of different types are unequal when either is a reference, as OPA
    /// evaluates them; two typed values of different types are a type error, as OPA's checker
    /// reports.
    fn equal(&mut self, span: Span, a: Term, b: Term) -> Result<(NodeId, Def), Error> {
        let def = self.both(a.def, b.def, span)?;
        let ty = match (self.type_of(&a.val), self.type_of(&b.val)) {
            (None, None) => {
                // Two untyped fields: a placeholder until a later pass knows a type. `compile`
                // fails if no pass does.
                if let Val::Field(name) = a.val {
                    self.unresolved
                        .get_or_insert(at(span, Kind::UnknownType(name)));
                }
                return Ok((self.push(Node::Bool(true), span)?, def));
            }
            (Some(x), Some(y)) if x != y => {
                if a.reference || b.reference {
                    return Ok((self.push(Node::Bool(false), span)?, def));
                }
                return Err(at(
                    span,
                    Kind::Type {
                        expected: a.val.describe(),
                        found: b.val.describe(),
                    },
                ));
            }
            (x, y) => x.or(y).expect("one side is typed"),
        };
        let a = self.resolve(a, ty, span)?;
        let b = self.resolve(b, ty, span)?;
        let def = self.both(a.def, b.def, span)?;
        let node = match (a.val, b.val) {
            (Val::Num(a), Val::Num(b)) => {
                let (l, r) = self.sides(a, b, span)?;
                Node::Eq(l, r)
            }
            (Val::Bool(a), Val::Bool(b)) | (Val::Bytes(a), Val::Bytes(b)) => Node::Eq(a, b),
            _ => unreachable!("both sides were resolved to one type"),
        };
        Ok((self.push(node, span)?, def))
    }

    fn type_of(&self, value: &Val) -> Option<FieldType> {
        match value {
            Val::Num(_) => Some(FieldType::U64),
            Val::Bool(_) => Some(FieldType::Bool),
            Val::Bytes(_) => Some(FieldType::Bytes),
            Val::Field(name) => self.types.get(name).copied(),
        }
    }

    /// Gives a field the type `ty`; a field is defined when the handler supplied it.
    fn resolve(&mut self, term: Term, ty: FieldType, span: Span) -> Result<Term, Error> {
        let Val::Field(name) = term.val else {
            return Ok(term);
        };
        let node = self.field(name, ty, span)?;
        let defined = self.push(Node::Defined(node), span)?;
        let def = self.both(
            term.def,
            Def {
                outer: None,
                inner: Some(defined),
            },
            span,
        )?;
        let val = match ty {
            FieldType::U64 => Val::Num(Num::term(node)),
            FieldType::Bool => Val::Bool(node),
            FieldType::Bytes => Val::Bytes(node),
        };
        Ok(Term { val, def, ..term })
    }

    fn field(&mut self, name: String, ty: FieldType, span: Span) -> Result<NodeId, Error> {
        if let Some(&first) = self.types.get(&name)
            && first != ty
        {
            return Err(at(
                span,
                Kind::FieldType {
                    name,
                    first,
                    second: ty,
                },
            ));
        }
        let node = self.b.input(&name, ty).map_err(|e| at(span, Kind::Ir(e)))?;
        self.types.insert(name, ty);
        Ok(node)
    }

    fn value(&mut self, expr: &Expr<'_>) -> Result<Term, Error> {
        let span = expr.span;
        Ok(match &expr.kind {
            ExprKind::Number(number) => Term::new(Val::Num(Num::constant(integer(*number, span)?))),
            ExprKind::String(value) => {
                let index = self
                    .b
                    .bytes(value.as_bytes())
                    .map_err(|e| at(span, Kind::Ir(e)))?;
                Term::new(Val::Bytes(self.push(Node::Bytes(index), span)?))
            }
            ExprKind::Bool(value) => Term::new(Val::Bool(self.push(Node::Bool(*value), span)?)),
            ExprKind::Index(table, key) if !matches!(key.kind, ExprKind::String(_)) => {
                self.lookup(span, table, key)?
            }
            ExprKind::Var(_) | ExprKind::Dot(..) | ExprKind::Index(..) => self.reference(expr)?,
            ExprKind::Arith(op, lhs, rhs) => self.arith(span, *op, lhs, rhs)?,
            ExprKind::Neg(inner) => {
                let (num, def) = self.operand(inner)?;
                Term {
                    val: Val::Num(num.negate()),
                    def,
                    reference: false,
                }
            }
            ExprKind::Compare(..) | ExprKind::In(..) => {
                let (node, def) = self.condition(expr)?;
                Term {
                    val: Val::Bool(node),
                    def,
                    reference: false,
                }
            }
            ExprKind::Set(_) | ExprKind::Array(_) | ExprKind::Unsupported(_) => {
                return Err(unsupported(span, construct(expr)));
            }
            ExprKind::Assign(..) => {
                return Err(unsupported(span, "assignment inside an expression"));
            }
        })
    }

    /// An arithmetic built-in. Its operands are evaluated before the statement it is in.
    fn arith(
        &mut self,
        span: Span,
        op: ArithOp,
        lhs: &Expr<'_>,
        rhs: &Expr<'_>,
    ) -> Result<Term, Error> {
        self.operator(builtin_of_arith(op), span)?;
        let (a, da) = self.operand(lhs)?;
        let (b, db) = self.operand(rhs)?;
        let def = self.both(da, db, span)?;
        let num = match op {
            ArithOp::Add => self.add(a, b, span)?,
            ArithOp::Sub => self.add(a, b.negate(), span)?,
            ArithOp::Mul => self.mul(a, b, span)?,
            ArithOp::Div => {
                let d = positive_constant(b).ok_or(at(rhs.span, Kind::Divisor))?;
                let d = u64::try_from(d).map_err(|_| at(rhs.span, Kind::Constant))?;
                let den = a.den.checked_mul(d).ok_or(at(span, Kind::Constant))?;
                Num { den, ..a }
            }
            ArithOp::Mod => {
                let modulus = positive_constant(b).ok_or(at(rhs.span, Kind::Divisor))?;
                let modulus = u64::try_from(modulus).map_err(|_| at(rhs.span, Kind::Constant))?;
                let dividend = self.integer(a, lhs.span)?;
                Num::term(self.push(Node::Mod(dividend, modulus), span)?)
            }
        };
        Ok(Term {
            val: Val::Num(num),
            def,
            reference: false,
        })
    }

    /// `data.<table>[key]`: the value at an integer key of a state table, which the owner
    /// signs a root of for each epoch. Undefined when the key holds nothing.
    fn lookup(&mut self, span: Span, table: &Expr<'_>, key: &Expr<'_>) -> Result<Term, Error> {
        let name = match path(table)?[..] {
            ["data", ref name @ ..] if !name.is_empty() => name.join("."),
            _ => {
                return Err(unsupported(
                    key.span,
                    "iteration or indexing by a non-string",
                ));
            }
        };
        // The key is evaluated before the reference.
        let (num, key_def) = self.operand(key)?;
        let key = self.integer(num, key.span)?;
        let table = self.b.table(&name).map_err(|e| at(span, Kind::Ir(e)))?;
        let node = self.push(Node::Lookup(table, key), span)?;
        let defined = self.push(Node::Defined(node), span)?;
        let def = self.both(
            key_def,
            Def {
                outer: None,
                inner: Some(defined),
            },
            span,
        )?;
        Ok(Term {
            val: Val::Num(Num::term(node)),
            def,
            reference: true,
        })
    }

    fn reference(&mut self, expr: &Expr<'_>) -> Result<Term, Error> {
        let span = expr.span;
        let path = path(expr)?;
        if let [name] = path[..] {
            if let Some(term) = self.locals.get(name) {
                return Ok(term.clone());
            }
            if let Some(decision) = self.decisions.iter().find(|d| d.name == name) {
                let node = self.decision(decision)?;
                // A rule without a default is undefined, not false, when no body holds.
                let inner = (!decision.default).then_some(node);
                return Ok(Term {
                    val: Val::Bool(node),
                    def: Def { outer: None, inner },
                    reference: false,
                });
            }
        }
        let reference = |val| Term {
            val,
            def: Def::default(),
            reference: true,
        };
        match path[..] {
            ["input", "subject", ref name @ ..] if !name.is_empty() => {
                let name = name.join(".");
                let Some(index) = self.schema.index(&name) else {
                    return Err(at(span, Kind::UnknownAttribute(name)));
                };
                let node = self.push(Node::Attribute(index), span)?;
                Ok(reference(Val::Num(Num::term(node))))
            }
            ["input", "request" | "resource", ref rest @ ..] if !rest.is_empty() => {
                Ok(reference(Val::Field(path[1..].join("."))))
            }
            ["input", ..] => Err(unsupported(span, format!("`{}`", path.join(".")))),
            ["data", ..] => Err(unsupported(
                span,
                "a `data` document other than a state table lookup",
            )),
            _ => Err(unsupported(
                span,
                format!("the variable or rule `{}`", path.join(".")),
            )),
        }
    }

    /// A number and when it is defined.
    fn num(&mut self, expr: &Expr<'_>) -> Result<(Num, Def), Error> {
        let term = self.value(expr)?;
        self.num_of(term, expr.span)
    }

    fn num_of(&mut self, term: Term, span: Span) -> Result<(Num, Def), Error> {
        let term = self.resolve(term, FieldType::U64, span)?;
        match term.val {
            Val::Num(num) => Ok((num, term.def)),
            other => Err(at(
                span,
                Kind::Type {
                    expected: "a number",
                    found: other.describe(),
                },
            )),
        }
    }

    /// A number that is an operand of a built-in, whose definedness is checked outside `not`.
    fn operand(&mut self, expr: &Expr<'_>) -> Result<(Num, Def), Error> {
        let (num, def) = self.num(expr)?;
        Ok((num, self.hoist(def, expr.span)?))
    }

    fn hoisted(&mut self, term: Term, span: Span) -> Result<Term, Error> {
        let def = self.hoist(term.def, span)?;
        Ok(Term { def, ..term })
    }

    /// The same conditions, all checked outside `not`.
    fn hoist(&mut self, def: Def, span: Span) -> Result<Def, Error> {
        Ok(Def {
            outer: self.all(def, span)?,
            inner: None,
        })
    }

    /// Both values defined.
    fn both(&mut self, a: Def, b: Def, span: Span) -> Result<Def, Error> {
        Ok(Def {
            outer: self.join(Node::And, a.outer, b.outer, span)?,
            inner: self.join(Node::And, a.inner, b.inner, span)?,
        })
    }

    /// The one condition under which a value is defined.
    fn all(&mut self, def: Def, span: Span) -> Result<Option<NodeId>, Error> {
        self.join(Node::And, def.outer, def.inner, span)
    }

    /// The node of a value that must be a non-negative integer, as for `in`.
    fn integer(&mut self, num: Num, span: Span) -> Result<NodeId, Error> {
        if num.den != 1 {
            return Err(at(span, Kind::Division));
        }
        if num.neg.is_some() || num.k < 0 {
            return Err(at(span, Kind::Subtraction));
        }
        let k = self.constant(num.k.unsigned_abs(), span)?;
        self.side(num.pos, k, span)
    }

    /// The two non-negative sides that compare like `a` and `b`.
    fn sides(&mut self, a: Num, b: Num, span: Span) -> Result<(NodeId, NodeId), Error> {
        let d = self.add(a, b.negate(), span)?;
        let (kl, kr) = if d.k >= 0 {
            (d.k.unsigned_abs(), 0)
        } else {
            (0, d.k.unsigned_abs())
        };
        let kl = self.constant(kl, span)?;
        let kr = self.constant(kr, span)?;
        Ok((self.side(d.pos, kl, span)?, self.side(d.neg, kr, span)?))
    }

    fn side(&mut self, a: Option<NodeId>, b: Option<NodeId>, span: Span) -> Result<NodeId, Error> {
        self.join(Node::Add, a, b, span)?
            .map_or_else(|| self.push(Node::Int(0), span), Ok)
    }

    fn constant(&mut self, k: u128, span: Span) -> Result<Option<NodeId>, Error> {
        if k == 0 {
            return Ok(None);
        }
        let k = u64::try_from(k).map_err(|_| at(span, Kind::Constant))?;
        self.push(Node::Int(k), span).map(Some)
    }

    fn add(&mut self, a: Num, b: Num, span: Span) -> Result<Num, Error> {
        let den = lcm(a.den, b.den).ok_or(at(span, Kind::Constant))?;
        let a = self.scale(a, den / a.den, span)?;
        let b = self.scale(b, den / b.den, span)?;
        Ok(Num {
            pos: self.join(Node::Add, a.pos, b.pos, span)?,
            neg: self.join(Node::Add, a.neg, b.neg, span)?,
            k: a.k.checked_add(b.k).ok_or(at(span, Kind::Constant))?,
            den,
        })
    }

    fn mul(&mut self, a: Num, b: Num, span: Span) -> Result<Num, Error> {
        let (c, n) = match (a.is_constant(), b.is_constant()) {
            (_, true) => (b, a),
            (true, false) => (a, b),
            (false, false) => return Err(at(span, Kind::Product)),
        };
        let magnitude = u64::try_from(c.k.unsigned_abs()).map_err(|_| at(span, Kind::Constant))?;
        let n = self.scale(n, magnitude, span)?;
        let den = n.den.checked_mul(c.den).ok_or(at(span, Kind::Constant))?;
        let n = Num { den, ..n };
        Ok(if c.k < 0 { n.negate() } else { n })
    }

    /// Multiplies numerator terms by `c`, keeping the denominator.
    fn scale(&mut self, n: Num, c: u64, span: Span) -> Result<Num, Error> {
        Ok(Num {
            pos: self.scale_term(n.pos, c, span)?,
            neg: self.scale_term(n.neg, c, span)?,
            k: n.k.checked_mul(c.into()).ok_or(at(span, Kind::Constant))?,
            den: n.den,
        })
    }

    fn scale_term(
        &mut self,
        t: Option<NodeId>,
        c: u64,
        span: Span,
    ) -> Result<Option<NodeId>, Error> {
        match (t, c) {
            (None, _) | (_, 0) => Ok(None),
            (Some(t), 1) => Ok(Some(t)),
            (Some(t), c) => self.push(Node::MulConst(t, c), span).map(Some),
        }
    }

    /// Joins two optional nodes with `op`; a missing node is the identity of `op`.
    fn join(
        &mut self,
        op: fn(NodeId, NodeId) -> Node,
        a: Option<NodeId>,
        b: Option<NodeId>,
        span: Span,
    ) -> Result<Option<NodeId>, Error> {
        match (a, b) {
            (Some(a), Some(b)) => self.push(op(a, b), span).map(Some),
            (a, b) => Ok(a.or(b)),
        }
    }

    fn push(&mut self, node: Node, span: Span) -> Result<NodeId, Error> {
        self.b.push(node).map_err(|e| match e {
            zkopa_ir::Error::TooWide { bits, .. } => at(span, Kind::TooWide(bits)),
            zkopa_ir::Error::KeyWidth { .. } => at(span, Kind::KeyWidth),
            e => at(span, Kind::Ir(e)),
        })
    }
}

/// An integer literal; Rego numbers may also be fractional, which the subset rejects.
fn integer(number: Number, span: Span) -> Result<i128, Error> {
    let magnitude = match number.magnitude {
        Magnitude::Int(magnitude) => i128::from(magnitude),
        Magnitude::Fraction => return Err(unsupported(span, "a floating-point number")),
        Magnitude::TooLarge => return Err(at(span, Kind::Constant)),
    };
    Ok(if number.negative {
        -magnitude
    } else {
        magnitude
    })
}

/// The value of a positive integer constant.
fn positive_constant(num: Num) -> Option<i128> {
    match num {
        Num {
            pos: None,
            neg: None,
            k,
            den: 1,
        } if k > 0 => Some(k),
        _ => None,
    }
}

fn lcm(a: u64, b: u64) -> Option<u64> {
    // Euclid's gcd: two registers stepped in place read more plainly than a fold or recursion.
    let (mut x, mut y) = (a, b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (a / x).checked_mul(b)
}
