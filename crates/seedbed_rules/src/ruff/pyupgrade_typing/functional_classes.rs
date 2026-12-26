use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::identifiers;
use crate::ruff::typing_places;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const TYPED_DICT: Rule = Rule {
    name: "convert-typed-dict-functional-to-class",
    summary: "a TypedDict declared by a call",
    advice: "declare it with a class statement",
    origin: Origin::Ruff("UP013"),
    exempt_roles: &[],
    check: Check::File(check_typed_dict),
};

pub(super) const NAMED_TUPLE: Rule = Rule {
    name: "convert-named-tuple-functional-to-class",
    summary: "a NamedTuple declared by a call",
    advice: "declare it with a class statement",
    origin: Origin::Ruff("UP014"),
    exempt_roles: &[],
    check: Check::File(check_named_tuple),
};

struct Call<'file> {
    arguments: &'file [NodeId],
    keywords: &'file [NodeId],
}

fn check_typed_dict(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ("TypedDict", typed_dict_converts), found);
}

fn check_named_tuple(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, ("NamedTuple", named_tuple_converts), found);
}

fn check(
    file: &FileContext<'_>,
    (member, converts): (&str, fn(&Ast, &Call<'_>) -> bool),
    found: &mut Diagnostics,
) {
    let ast = file.ast;
    for statement in ast.of_kind(NodeType::Assign) {
        let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(statement) else {
            continue;
        };
        let [target] = ast.list(*targets) else {
            continue;
        };
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target) else {
            continue;
        };
        let NodeKind::Expr(Expr::Call {
            func,
            args,
            keywords,
        }) = ast.kind(*value)
        else {
            continue;
        };
        if !typing_places::is_typing(file, Place::file(*func), member) {
            continue;
        }
        let call = Call {
            arguments: ast.list(*args),
            keywords: ast.list(*keywords),
        };
        if converts(ast, &call) {
            let name = ast.identifier(*id);
            let message = format!("convert `{name}` from `{member}` functional to class syntax");
            found.push(file, statement, message);
        }
    }
}

fn typed_dict_converts(ast: &Ast, call: &Call<'_>) -> bool {
    match (call.arguments, call.keywords) {
        ([_], keywords) => keywords.iter().all(|keyword| is_named(ast, *keyword)),
        ([_, fields], _) => has_field_keys(ast, *fields),
        _ => false,
    }
}

fn has_field_keys(ast: &Ast, fields: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(fields) {
        let keys = ast.optional_list(*keys);
        return keys
            .iter()
            .all(|key| key.is_some_and(|key| is_field_key(ast, key)));
    }
    let NodeKind::Expr(Expr::Call { func, keywords, .. }) = ast.kind(fields) else {
        return false;
    };
    let is_dict = matches!(
        ast.kind(*func),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "dict"
    );
    is_dict
        && ast
            .list(*keywords)
            .iter()
            .all(|keyword| is_named(ast, *keyword))
}

fn named_tuple_converts(ast: &Ast, call: &Call<'_>) -> bool {
    match (call.arguments, call.keywords) {
        ([_], keywords) => keywords.iter().all(|keyword| is_named(ast, *keyword)),
        ([_, fields], []) => has_field_pairs(ast, *fields),
        _ => false,
    }
}

fn has_field_pairs(ast: &Ast, fields: NodeId) -> bool {
    let NodeKind::Expr(Expr::List { elts, .. }) = ast.kind(fields) else {
        return false;
    };
    ast.list(*elts)
        .iter()
        .all(|field| is_field_pair(ast, *field))
}

fn is_named(ast: &Ast, keyword: NodeId) -> bool {
    matches!(ast.kind(keyword), NodeKind::Keyword(keyword) if keyword.arg.is_some())
}

fn field_name(ast: &Ast, node: NodeId) -> Option<String> {
    let Some(Constant::Text(text)) = ast.constant(node) else {
        return None;
    };
    Some(text.into_owned()).filter(|text| identifiers::is_identifier(text))
}

fn is_field_key(ast: &Ast, key: NodeId) -> bool {
    field_name(ast, key).is_some_and(|name| !name.starts_with("__"))
}

fn is_field_pair(ast: &Ast, field: NodeId) -> bool {
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(field) else {
        return false;
    };
    let [name, annotation] = ast.list(*elts) else {
        return false;
    };
    let starred = matches!(ast.kind(*annotation), NodeKind::Expr(Expr::Starred { .. }));
    !starred
        && field_name(ast, *name)
            .is_some_and(|name| !(name.starts_with("__") && name.ends_with("__")))
}
