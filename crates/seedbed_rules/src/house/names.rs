use std::borrow::Cow;

use seedbed_project::Role;
use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Operator, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::house::bound_names::{Bound, Form, first_bindings, is_dunder, report};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const GENERIC_SUFFIXES: [&str; 7] = [
    "Manager",
    "Service",
    "Helper",
    "Utils",
    "Handler",
    "Processor",
    "Data",
];

pub(crate) const NAMES: Rule = Rule {
    name: "names",
    summary: "a name that does not say what it holds or returns",
    advice: "name the thing for what it returns or is",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Returns {
    Optional,
    Nothing,
    Value,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_module(file, found);
    check_shapes(file, found);
    for node in file.ast.of_kinds(&[
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::ClassDef,
    ]) {
        check_return(file, node, found);
        check_class(file, node, found);
    }
}

fn check_module(file: &FileContext<'_>, found: &mut Diagnostics) {
    let module = file.place.path.rsplit('/').next().unwrap_or_default();
    let numbered = module.starts_with(|first: char| first.is_ascii_digit());
    if numbered && file.place.role != Role::Migration {
        let message = "numbered module must define a Django migration under migrations/";
        let start = TextRange { start: 0, end: 0 };
        found.push_range(&file.place, start, message.to_owned());
    }
}

fn check_shapes(file: &FileContext<'_>, found: &mut Diagnostics) {
    let is_faulty =
        |bound: &Bound<'_>| bound.form != Form::Rest && shape_fault(&bound.name).is_some();
    for bound in first_bindings(file.ast, is_faulty) {
        if let Some(message) = shape_fault(&bound.name) {
            report(file, bound.node, message, found);
        }
    }
}

fn shape_fault(name: &str) -> Option<String> {
    let bare = name.trim_matches('_');
    if is_dunder(name) || bare.starts_with(char::is_uppercase) {
        return None;
    }
    if bare.chars().count() == 1 {
        return Some(format!("name {name} is a single letter; say what it holds"));
    }
    is_welded(bare)
        .then(|| format!("name {name} welds a single letter or digit onto a word; spell it out"))
}

fn is_welded(bare: &str) -> bool {
    let single = |byte: &u8| byte.is_ascii_lowercase() || byte.is_ascii_digit();
    let bytes = bare.as_bytes();
    let prefix = matches!(bytes, [first, b'_', ..] if single(first));
    let suffix = matches!(bytes, [.., b'_', last] if single(last));
    prefix || suffix
}

fn check_return(file: &FileContext<'_>, function: NodeId, found: &mut Diagnostics) {
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            returns: Some(annotation),
            ..
        }
        | Stmt::AsyncFunctionDef {
            returns: Some(annotation),
            ..
        },
    ) = file.ast.kind(function)
    else {
        return;
    };
    let name = file.ast.function_name(function).unwrap_or_default();
    if let Some(message) = return_fault(&name, returns(file.ast, *annotation)) {
        report(file, function, message, found);
    }
}

fn return_fault(name: &str, returns: Returns) -> Option<String> {
    let bare = name.trim_start_matches('_');
    let getter = bare.starts_with("get_") || bare.starts_with("fetch_");
    if getter && returns == Returns::Optional {
        return Some(format!("{name} may return None; name it find_* or raise"));
    }
    let finder = bare.starts_with("find_") && returns == Returns::Value;
    finder.then(|| format!("{name} never returns None; name it get_* or return | None"))
}

fn returns(ast: &Ast, annotation: NodeId) -> Returns {
    if let Some(quoted) = ast.quoted_annotation(annotation) {
        return returns(quoted.ast(), quoted.ast().root());
    }
    if is_none(ast, annotation) {
        return Returns::Nothing;
    }
    if is_optional_form(ast, annotation) || is_none_union(ast, annotation) {
        return Returns::Optional;
    }
    Returns::Value
}

fn is_none(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::None)
    )
}

fn is_optional_form(ast: &Ast, annotation: NodeId) -> bool {
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(annotation) else {
        return false;
    };
    match &*last_segment(ast, *value) {
        "Optional" => true,
        "Union" => has_none_member(ast, *slice),
        _ => false,
    }
}

fn last_segment(ast: &Ast, node: NodeId) -> Cow<'_, str> {
    if let NodeKind::Expr(Expr::Name { id: name, .. } | Expr::Attribute { attr: name, .. }) =
        ast.kind(node)
    {
        return ast.identifier(*name);
    }
    Cow::Borrowed("")
}

fn has_none_member(ast: &Ast, slice: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(slice) {
        return ast.list(*elts).iter().any(|member| is_none(ast, *member));
    }
    is_none(ast, slice)
}

fn is_none_union(ast: &Ast, annotation: NodeId) -> bool {
    let mut waiting = vec![annotation];
    while let Some(member) = waiting.pop() {
        if let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::BitOr,
            right,
        }) = ast.kind(member)
        {
            waiting.extend([*left, *right]);
        } else if member.0 != annotation.0 && is_none(ast, member) {
            return true;
        }
    }
    false
}

fn check_class(file: &FileContext<'_>, class: NodeId, found: &mut Diagnostics) {
    let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = file.ast.kind(class) else {
        return;
    };
    let name = &*file.ast.identifier(*name);
    if GENERIC_SUFFIXES.iter().any(|suffix| name.ends_with(suffix)) {
        let message = format!("generic class name {name}; name what it is");
        report(file, class, message, found);
    }
}
