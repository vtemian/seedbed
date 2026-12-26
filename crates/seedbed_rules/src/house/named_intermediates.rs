use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const MUTATORS: [&str; 13] = [
    "append",
    "extend",
    "insert",
    "pop",
    "popitem",
    "remove",
    "clear",
    "update",
    "setdefault",
    "sort",
    "reverse",
    "__setitem__",
    "__delitem__",
];
const DUNDERS: [&str; 7] = [
    "__getitem__",
    "__setitem__",
    "__delitem__",
    "__getattr__",
    "__setattr__",
    "__delattr__",
    "__contains__",
];
const JUDGED: [NodeType; 4] = [
    NodeType::Attribute,
    NodeType::Subscript,
    NodeType::Call,
    NodeType::Lambda,
];
const READ_THROUGH: &str = "an `or` fallback is read through in one expression; name it first (found = record.get('key') or {})";
const MUTATING_LAMBDA: &str =
    "a lambda mutates its argument; write a named function that returns the new value";
const DUNDER_CALL: &str =
    "an item or attribute dunder is called by name; use the operator in a named function";

pub(crate) const NAMED_INTERMEDIATES: Rule = Rule {
    name: "named-intermediates",
    summary: "an expression that reads through a fallback, mutates in a lambda or calls a dunder",
    advice: "split the expression into named temporaries; a callback that changes state is a named function",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&JUDGED) {
        for message in faults(file.ast, node).into_iter().flatten() {
            match file.ast.enclosing_dotted_name(node) {
                Some(subject) => found.push_named(file, node, &subject, message.to_owned()),
                None => found.push(file, node, message.to_owned()),
            }
        }
    }
}

fn faults(ast: &Ast, node: NodeId) -> [Option<&'static str>; 3] {
    let NodeKind::Expr(expression) = ast.kind(node) else {
        return [None; 3];
    };
    let read = receiver(expression).is_some_and(|read| is_fallback(ast, read));
    let mutating = matches!(
        expression,
        Expr::Lambda { body, .. } if calls_attribute(ast, *body, &MUTATORS)
    );
    [
        read.then_some(READ_THROUGH),
        mutating.then_some(MUTATING_LAMBDA),
        calls_attribute(ast, node, &DUNDERS).then_some(DUNDER_CALL),
    ]
}

fn receiver(expression: &Expr) -> Option<NodeId> {
    if let Expr::Attribute { value, .. }
    | Expr::Subscript { value, .. }
    | Expr::Call { func: value, .. } = expression
    {
        return Some(*value);
    }
    None
}

fn is_fallback(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::BoolOp {
            op: BoolOperator::Or,
            ..
        })
    )
}

fn calls_attribute(ast: &Ast, node: NodeId, names: &[&str]) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
        return false;
    };
    let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(*func) else {
        return false;
    };
    names.contains(&&*ast.identifier(*attr))
}
