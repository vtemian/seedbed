use seedbed_python::{Expr, LiteralKind, Mod, NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const ATTRIBUTE: &str =
    "attribute docstring: a string under a constant or a field is still a docstring";

pub(crate) const NO_DOCSTRINGS: Rule = Rule {
    name: "no-docstrings",
    summary: "a statement that is only a string",
    advice: "delete the docstring; say it in the name, the types or a test",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kind(NodeType::Expr) {
        let Some(string) = lone_string(file, statement) else {
            continue;
        };
        report(file, statement, string, found);
    }
}

fn lone_string(file: &FileContext<'_>, statement: NodeId) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::Expr { value }) = file.ast.kind(statement) else {
        return None;
    };
    let NodeKind::Expr(Expr::Constant { value: literal, .. }) = file.ast.kind(*value) else {
        return None;
    };
    matches!(literal.kind, LiteralKind::Str).then_some(*value)
}

fn report(file: &FileContext<'_>, statement: NodeId, string: NodeId, found: &mut Diagnostics) {
    let owner = file.ast.parent(statement);
    let documented = owner.and_then(|owner| documented(file.ast.kind(owner)));
    let first = documented.filter(|(_, body)| is_first(file, *body, statement));
    let Some((name, _)) = first else {
        let subject = file.ast.enclosing_dotted_name(string);
        let range = file.ast.range(string);
        found.push_range_within(&file.place, range, subject.as_deref(), ATTRIBUTE.to_owned());
        return;
    };
    let Some(name) = name else {
        found.push(file, string, "module docstring".to_owned());
        return;
    };
    let message = format!("docstring on {}", file.ast.identifier(name));
    let subject = owner.and_then(|owner| file.ast.dotted_name(owner));
    found.push_named(file, string, &subject.unwrap_or_default(), message);
}

fn documented(kind: &NodeKind) -> Option<(Option<TextRange>, NodeList)> {
    if let NodeKind::Mod(Mod::Module { body, .. }) = kind {
        return Some((None, *body));
    }
    if let NodeKind::Stmt(
        Stmt::FunctionDef { name, body, .. }
        | Stmt::AsyncFunctionDef { name, body, .. }
        | Stmt::ClassDef { name, body, .. },
    ) = kind
    {
        return Some((Some(*name), *body));
    }
    None
}

fn is_first(file: &FileContext<'_>, body: NodeList, statement: NodeId) -> bool {
    file.ast
        .list(body)
        .first()
        .is_some_and(|first| first.0 == statement.0)
}
