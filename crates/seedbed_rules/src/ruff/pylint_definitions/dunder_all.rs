use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{BindingKind, Place};

use super::names_builtin;
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const INVALID_ALL_FORMAT: Rule = Rule {
    name: "invalid-all-format",
    summary: "__all__ assigned something that is not a list or a tuple",
    advice: "assign a list or a tuple of strings",
    origin: Origin::Ruff("PLE0605"),
    exempt_roles: &[],
    check: Check::File(check_format),
};

pub(super) const INVALID_ALL_OBJECT: Rule = Rule {
    name: "invalid-all-object",
    summary: "__all__ holding something that is not a string",
    advice: "list only the names as strings",
    origin: Origin::Ruff("PLE0604"),
    exempt_roles: &[],
    check: Check::File(check_object),
};

#[derive(Clone, Copy, Default)]
struct Flaws {
    format: bool,
    object: bool,
}

fn check_format(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(
        file,
        found,
        |flaws| flaws.format,
        "invalid format for __all__, it must be a tuple or a list",
    );
}

fn check_object(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(
        file,
        found,
        |flaws| flaws.object,
        "invalid object in __all__, it must contain only strings",
    );
}

fn report(
    file: &FileContext<'_>,
    found: &mut Diagnostics,
    wanted: fn(Flaws) -> bool,
    message: &str,
) {
    let flawed = flawed_statements(file, wanted);
    if flawed.is_empty() {
        return;
    }
    let module = file.semantic.module_scope();
    for (_, binding) in file.semantic.bindings() {
        if binding.written_in != module
            || binding.place.quoted.is_some()
            || !matches!(
                binding.kind,
                BindingKind::Assignment
                    | BindingKind::AugmentedAssignment
                    | BindingKind::AnnotatedAssignment
                    | BindingKind::NamedExpression
            )
        {
            continue;
        }
        let statement = file.ast.enclosing_statement(binding.place.node);
        if statement.is_some_and(|statement| flawed.contains(&statement.0)) {
            found.push_range(&file.place, binding.range, message.to_owned());
        }
    }
}

fn flawed_statements(file: &FileContext<'_>, wanted: fn(Flaws) -> bool) -> HashSet<u32> {
    let kinds = [NodeType::Assign, NodeType::AugAssign, NodeType::AnnAssign];
    let mut flawed = HashSet::new();
    for statement in file.ast.of_kinds(&kinds) {
        let Some((target, value)) = assignment(file.ast, statement) else {
            continue;
        };
        if !is_all(file.ast, target)
            || file.semantic.scope_of(Place::file(statement)) != Some(file.semantic.module_scope())
        {
            continue;
        }
        if wanted(flaws_of(file, value)) {
            flawed.insert(statement.0);
        }
    }
    flawed
}

fn assignment(ast: &Ast, statement: NodeId) -> Option<(NodeId, NodeId)> {
    let NodeKind::Stmt(statement) = ast.kind(statement) else {
        return None;
    };
    if let Stmt::Assign { targets, value, .. } = statement {
        return ast.list(*targets).first().map(|target| (*target, *value));
    }
    if let Stmt::AugAssign { target, value, .. }
    | Stmt::AnnAssign {
        target,
        value: Some(value),
        ..
    } = statement
    {
        return Some((*target, *value));
    }
    None
}

fn flaws_of(file: &FileContext<'_>, value: NodeId) -> Flaws {
    let mut flaws = Flaws::default();
    let mut left = value;
    while let NodeKind::Expr(Expr::BinOp {
        left: inner, right, ..
    }) = file.ast.kind(left)
    {
        read_operand(file, *right, &mut flaws);
        left = *inner;
    }
    read_operand(file, left, &mut flaws);
    flaws
}

fn read_operand(file: &FileContext<'_>, operand: NodeId, flaws: &mut Flaws) {
    let mut node = operand;
    while let NodeKind::Expr(Expr::NamedExpr { value, .. }) = file.ast.kind(node) {
        node = *value;
    }
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = kind {
        read_elements(file.ast, *elts, flaws);
    } else if let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = kind
        && keywords.len == 0
        && args.len <= 1
        && is_sequence_type(file, *func)
    {
        read_argument(file.ast, *args, flaws);
    } else if !is_unread(file.ast, node) {
        flaws.format = true;
    }
}

fn is_unread(ast: &Ast, node: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(node) {
        return ast.identifier(*attr) == "__all__";
    }
    matches!(ast.kind(node), NodeKind::Expr(Expr::ListComp { .. })) || is_all(ast, node)
}

fn read_argument(ast: &Ast, arguments: NodeList, flaws: &mut Flaws) {
    let Some(argument) = ast.list(arguments).first() else {
        return;
    };
    if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. } | Expr::Set { elts }) =
        ast.kind(*argument)
    {
        read_elements(ast, *elts, flaws);
    }
}

fn is_sequence_type(file: &FileContext<'_>, function: NodeId) -> bool {
    let mut named = function;
    if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(function) {
        named = *value;
    }
    ["tuple", "list"]
        .iter()
        .any(|name| names_builtin(file, named, name))
}

fn read_elements(ast: &Ast, elements: NodeList, flaws: &mut Flaws) {
    let all_text = ast
        .list(elements)
        .iter()
        .all(|element| matches!(ast.constant(*element), Some(Constant::Text(_))));
    flaws.object |= !all_text;
}

fn is_all(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "__all__")
}
