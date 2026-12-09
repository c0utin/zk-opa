//! The one traversal of a policy's nodes, shared by every way of computing a policy.
//!
//! A [`Backend`] says what each operation means: the reference evaluator computes values in the
//! clear, and a prover builds constraints. [`interpret`] walks the arena once in node order and
//! asks the backend for each node, so every backend sees the same nodes, in the same order,
//! with the same widths. Two backends can only disagree inside one operation, which is where
//! each can be tested on its own.

use crate::{FieldType, Node, NodeId, Policy, Type};

/// What each node operation computes. Operands are values the backend returned earlier.
///
/// Every integer operand is below `2^bits` of its node's type, at most [`crate::MAX_BITS`],
/// and every boolean is a boolean: the type check guarantees both, so a backend may rely on
/// them for soundness.
pub trait Backend {
    type Int: Clone;
    type Bool: Clone;
    type Bytes: Clone;
    type Error;

    fn int(&mut self, value: u64) -> Result<Self::Int, Self::Error>;
    fn bool(&mut self, value: bool) -> Result<Self::Bool, Self::Error>;
    fn bytes(&mut self, value: &[u8]) -> Result<Self::Bytes, Self::Error>;
    /// The public input at `index` of the layout, of the field's type. When the input was not
    /// supplied, its value is 0, false or empty, which no defined use reads.
    fn input(&mut self, index: u32, ty: FieldType) -> Result<Slot<Self>, Self::Error>;
    /// Whether the public input at `index` was supplied.
    fn input_defined(&mut self, index: u32) -> Result<Self::Bool, Self::Error>;
    /// The private attribute at `index` of the schema, below `2^64`.
    fn attribute(&mut self, index: u32) -> Result<Self::Int, Self::Error>;
    fn add(&mut self, a: &Self::Int, b: &Self::Int) -> Result<Self::Int, Self::Error>;
    fn mul_const(&mut self, a: &Self::Int, c: u64) -> Result<Self::Int, Self::Error>;
    /// `a % c`, for `a` below `2^bits` and `c > 0`.
    fn rem(&mut self, a: &Self::Int, bits: u32, c: u64) -> Result<Self::Int, Self::Error>;
    /// `a < b` when `strict`, else `a <= b`, for both below `2^bits`.
    fn le(
        &mut self,
        a: &Self::Int,
        b: &Self::Int,
        bits: u32,
        strict: bool,
    ) -> Result<Self::Bool, Self::Error>;
    fn eq_int(&mut self, a: &Self::Int, b: &Self::Int) -> Result<Self::Bool, Self::Error>;
    fn eq_bool(&mut self, a: &Self::Bool, b: &Self::Bool) -> Result<Self::Bool, Self::Error>;
    fn eq_bytes(&mut self, a: &Self::Bytes, b: &Self::Bytes) -> Result<Self::Bool, Self::Error>;
    fn and(&mut self, a: &Self::Bool, b: &Self::Bool) -> Result<Self::Bool, Self::Error>;
    fn or(&mut self, a: &Self::Bool, b: &Self::Bool) -> Result<Self::Bool, Self::Error>;
    fn not(&mut self, a: &Self::Bool) -> Result<Self::Bool, Self::Error>;
    /// Whether `a` is in `set`, which is strictly increasing.
    fn member(&mut self, a: &Self::Int, set: &[u64]) -> Result<Self::Bool, Self::Error>;
    /// The value at `key`, below `2^64`, of the state table at `table` in [`Policy::tables`],
    /// and whether the key holds one; the value is 0 when it does not. Called once per lookup
    /// node, in node order.
    fn lookup(
        &mut self,
        table: u32,
        key: &Self::Int,
    ) -> Result<(Self::Int, Self::Bool), Self::Error>;
}

/// The value of one node: an integer, a boolean or bytes, as its type says.
pub enum Slot<B: Backend + ?Sized> {
    Int(B::Int),
    Bool(B::Bool),
    Bytes(B::Bytes),
}

impl<B: Backend + ?Sized> Clone for Slot<B> {
    fn clone(&self) -> Self {
        match self {
            Slot::Int(v) => Slot::Int(v.clone()),
            Slot::Bool(v) => Slot::Bool(v.clone()),
            Slot::Bytes(v) => Slot::Bytes(v.clone()),
        }
    }
}

/// Computes `policy` with `backend` and returns the value of its root.
pub fn interpret<B: Backend>(policy: &Policy, backend: &mut B) -> Result<B::Bool, B::Error> {
    let bits = |id: NodeId| match policy.types()[id.index()] {
        Type::Int { bits } => bits,
        _ => unreachable!("the type check makes this operand an integer"),
    };
    // Each slot reads the slots of its operands, which precede it, so the arena fills in order
    // rather than through an iterator that cannot see what it already produced.
    let mut slots: Vec<Slot<B>> = Vec::with_capacity(policy.nodes().len());
    // Whether each lookup's key holds a value, by node.
    let mut found: Vec<Option<B::Bool>> = vec![None; policy.nodes().len()];
    for &node in policy.nodes() {
        let int = |id: NodeId| match &slots[id.index()] {
            Slot::Int(v) => v,
            _ => unreachable!("the type check makes this operand an integer"),
        };
        let boolean = |id: NodeId| match &slots[id.index()] {
            Slot::Bool(v) => v,
            _ => unreachable!("the type check makes this operand a boolean"),
        };
        let slot = match node {
            Node::Int(c) => Slot::Int(backend.int(c)?),
            Node::Bool(b) => Slot::Bool(backend.bool(b)?),
            Node::Bytes(i) => Slot::Bytes(backend.bytes(policy.bytes(i))?),
            Node::Input(k) => backend.input(k, policy.inputs()[k as usize].ty)?,
            Node::Attribute(k) => Slot::Int(backend.attribute(k)?),
            Node::Add(a, b) => Slot::Int(backend.add(int(a), int(b))?),
            Node::MulConst(a, c) => Slot::Int(backend.mul_const(int(a), c)?),
            Node::Mod(a, c) => Slot::Int(backend.rem(int(a), bits(a), c)?),
            Node::Lt(a, b) => Slot::Bool(backend.le(int(a), int(b), bits(a).max(bits(b)), true)?),
            Node::Le(a, b) => {
                Slot::Bool(backend.le(int(a), int(b), bits(a).max(bits(b)), false)?)
            }
            Node::Eq(a, b) => Slot::Bool(match (&slots[a.index()], &slots[b.index()]) {
                (Slot::Int(x), Slot::Int(y)) => backend.eq_int(x, y)?,
                (Slot::Bool(x), Slot::Bool(y)) => backend.eq_bool(x, y)?,
                (Slot::Bytes(x), Slot::Bytes(y)) => backend.eq_bytes(x, y)?,
                _ => unreachable!("the type check gives both operands one type"),
            }),
            Node::And(a, b) => Slot::Bool(backend.and(boolean(a), boolean(b))?),
            Node::Or(a, b) => Slot::Bool(backend.or(boolean(a), boolean(b))?),
            Node::Not(a) => Slot::Bool(backend.not(boolean(a))?),
            Node::In(a, s) => Slot::Bool(backend.member(int(a), policy.set(s))?),
            Node::Lookup(t, k) => {
                let (value, holds) = backend.lookup(t, int(k))?;
                found[slots.len()] = Some(holds);
                Slot::Int(value)
            }
            Node::Defined(a) => Slot::Bool(match policy.nodes()[a.index()] {
                Node::Input(k) => backend.input_defined(k)?,
                // The type check makes the operand an input or a lookup, which precedes this.
                _ => found[a.index()]
                    .clone()
                    .expect("a lookup precedes its definedness"),
            }),
        };
        slots.push(slot);
    }
    match slots.swap_remove(policy.root().index()) {
        Slot::Bool(v) => Ok(v),
        _ => unreachable!("the type check makes the root a boolean"),
    }
}
