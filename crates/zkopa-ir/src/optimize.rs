//! Rewrites a policy into an equivalent one with fewer nodes.
//!
//! Constants are folded, the identities of `and`, `or`, `not`, `+`, `*` and `%` are applied,
//! and nodes the root does not use are dropped, with the state tables only they read. Every
//! rewrite holds in the reference evaluator, so a sound backend computes the same decision for
//! both policies. The input layout is kept as it is: it is the handler's contract.

use crate::{Builder, Node, NodeId, Policy};

impl Policy {
    /// The same decision, with constants folded and unused nodes dropped.
    pub fn optimize(&self) -> Policy {
        let everything = vec![true; self.nodes.len()];
        let folded = rebuild(self, &everything, true);
        let used = used(&folded);
        rebuild(&folded, &used, false)
    }
}

/// The operands of a node.
fn operands(node: Node) -> impl Iterator<Item = NodeId> {
    let (a, b) = match node {
        Node::Add(a, b)
        | Node::Lt(a, b)
        | Node::Le(a, b)
        | Node::Eq(a, b)
        | Node::And(a, b)
        | Node::Or(a, b) => (Some(a), Some(b)),
        Node::MulConst(a, _)
        | Node::Mod(a, _)
        | Node::Not(a)
        | Node::In(a, _)
        | Node::Defined(a) => (Some(a), None),
        Node::Lookup(_, k) => (Some(k), None),
        Node::Int(_) | Node::Bool(_) | Node::Bytes(_) | Node::Input(_) | Node::Attribute(_) => {
            (None, None)
        }
    };
    a.into_iter().chain(b)
}

/// Which nodes the root depends on. Operands precede their users, so one backward pass sees
/// every user before its operands.
fn used(policy: &Policy) -> Vec<bool> {
    let mut used = vec![false; policy.nodes.len()];
    used[policy.root.index()] = true;
    for (i, &node) in policy.nodes.iter().enumerate().rev() {
        if used[i] {
            operands(node).for_each(|operand| used[operand.index()] = true);
        }
    }
    used
}

/// Pushes the kept nodes of `policy` into a new builder, folding them when `fold` is set.
fn rebuild(policy: &Policy, keep: &[bool], fold: bool) -> Policy {
    let mut b = Builder::with_attributes(policy.attributes);
    for field in &policy.inputs {
        b.field(field.clone())
            .expect("a policy's layout has distinct names");
    }
    // A dropped node is never an operand of a kept one, so its slot is never read.
    let mut map = vec![NodeId(u32::MAX); policy.nodes.len()];
    for (i, &node) in policy.nodes.iter().enumerate() {
        if !keep[i] {
            continue;
        }
        let m = |id: NodeId| map[id.index()];
        let node = match node {
            Node::Bytes(k) => Node::Bytes(b.bytes(policy.bytes(k)).expect("fits as before")),
            Node::In(a, s) => Node::In(m(a), b.set(policy.set(s).to_vec()).expect("fits")),
            Node::Lookup(t, k) => {
                Node::Lookup(b.table(&policy.tables[t as usize]).expect("fits"), m(k))
            }
            Node::Add(x, y) => Node::Add(m(x), m(y)),
            Node::MulConst(x, c) => Node::MulConst(m(x), c),
            Node::Mod(x, c) => Node::Mod(m(x), c),
            Node::Lt(x, y) => Node::Lt(m(x), m(y)),
            Node::Le(x, y) => Node::Le(m(x), m(y)),
            Node::Eq(x, y) => Node::Eq(m(x), m(y)),
            Node::And(x, y) => Node::And(m(x), m(y)),
            Node::Or(x, y) => Node::Or(m(x), m(y)),
            Node::Not(x) => Node::Not(m(x)),
            Node::Defined(x) => Node::Defined(m(x)),
            leaf @ (Node::Int(_) | Node::Bool(_) | Node::Input(_) | Node::Attribute(_)) => leaf,
        };
        let folded = if fold {
            simplify(&b, node)
        } else {
            Folded::Node(node)
        };
        map[i] = match folded {
            Folded::Same(id) => id,
            // A rewrite never widens a value, so what type-checked before still does.
            Folded::Node(node) => b.push(node).expect("a rewrite of a valid node is valid"),
        };
    }
    b.finish(policy.path.clone(), map[policy.root.index()])
        .expect("the root keeps its boolean type")
}

enum Folded {
    /// The node equals one already pushed.
    Same(NodeId),
    Node(Node),
}

/// The simplest node equal to `node`, whose operands are already in `b`.
fn simplify(b: &Builder, node: Node) -> Folded {
    use Folded::{Node as New, Same};
    let int = |id: NodeId| match b.nodes[id.index()] {
        Node::Int(c) => Some(c),
        _ => None,
    };
    let boolean = |id: NodeId| match b.nodes[id.index()] {
        Node::Bool(v) => Some(v),
        _ => None,
    };
    match node {
        Node::Add(x, y) => match (int(x), int(y)) {
            (Some(p), Some(q)) => p.checked_add(q).map_or(New(node), |c| New(Node::Int(c))),
            (Some(0), _) => Same(y),
            (_, Some(0)) => Same(x),
            _ => New(node),
        },
        Node::MulConst(_, 0) => New(Node::Int(0)),
        Node::MulConst(x, 1) => Same(x),
        Node::MulConst(x, c) => int(x)
            .and_then(|p| p.checked_mul(c))
            .map_or(New(node), |v| New(Node::Int(v))),
        Node::Mod(_, 1) => New(Node::Int(0)),
        Node::Mod(x, c) => int(x).map_or(New(node), |p| New(Node::Int(p % c))),
        Node::Lt(x, y) if x == y => New(Node::Bool(false)),
        Node::Le(x, y) if x == y => New(Node::Bool(true)),
        Node::Eq(x, y) if x == y => New(Node::Bool(true)),
        Node::Lt(x, y) => fold2(int(x), int(y), |p, q| p < q, node),
        Node::Le(x, y) => fold2(int(x), int(y), |p, q| p <= q, node),
        Node::Eq(x, y) => match (b.nodes[x.index()], b.nodes[y.index()]) {
            (Node::Int(p), Node::Int(q)) => New(Node::Bool(p == q)),
            (Node::Bool(p), Node::Bool(q)) => New(Node::Bool(p == q)),
            // Bytes constants are interned, so equal bytes have one index.
            (Node::Bytes(p), Node::Bytes(q)) => New(Node::Bool(p == q)),
            _ => New(node),
        },
        Node::And(x, y) if x == y => Same(x),
        Node::Or(x, y) if x == y => Same(x),
        Node::And(x, y) => match (boolean(x), boolean(y)) {
            (Some(false), _) | (_, Some(false)) => New(Node::Bool(false)),
            (Some(true), _) => Same(y),
            (_, Some(true)) => Same(x),
            _ => New(node),
        },
        Node::Or(x, y) => match (boolean(x), boolean(y)) {
            (Some(true), _) | (_, Some(true)) => New(Node::Bool(true)),
            (Some(false), _) => Same(y),
            (_, Some(false)) => Same(x),
            _ => New(node),
        },
        Node::Not(x) => match b.nodes[x.index()] {
            Node::Bool(v) => New(Node::Bool(!v)),
            Node::Not(inner) => Same(inner),
            _ => New(node),
        },
        Node::In(x, s) => int(x).map_or(New(node), |v| {
            New(Node::Bool(b.sets[s as usize].binary_search(&v).is_ok()))
        }),
        _ => New(node),
    }
}

fn fold2(x: Option<u64>, y: Option<u64>, op: impl Fn(u64, u64) -> bool, node: Node) -> Folded {
    match (x, y) {
        (Some(p), Some(q)) => Folded::Node(Node::Bool(op(p, q))),
        _ => Folded::Node(node),
    }
}
