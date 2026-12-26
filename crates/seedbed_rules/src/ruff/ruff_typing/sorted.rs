use std::cmp::Ordering;

use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::{call_arguments, constant_values, natural_order, sites};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNSORTED_ALL: Rule = Rule {
    name: "unsorted-dunder-all",
    summary: "__all__ out of order",
    advice: "sort constants first, then classes, then the rest",
    origin: Origin::Ruff("RUF022"),
    exempt_roles: &[],
    check: Check::File(check_all),
};

pub(super) const UNSORTED_SLOTS: Rule = Rule {
    name: "unsorted-dunder-slots",
    summary: "__slots__ out of order",
    advice: "sort the names",
    origin: Origin::Ruff("RUF023"),
    exempt_roles: &[],
    check: Check::File(check_slots),
};

#[derive(Clone, Copy)]
enum Style {
    Natural,
    Isort,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Category {
    Constant,
    Class,
    Other,
}

fn check_all(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::Assign, NodeType::AugAssign, NodeType::AnnAssign];
    for statement in file.ast.of_kinds(&kinds) {
        let Some((target, value)) = written_to(file.ast, statement) else {
            continue;
        };
        if is_named(file.ast, target, "__all__") && is_at_module_level(file, statement) {
            report_all(file, value, found);
        }
    }
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let ([value], []) = (call.args, call.keywords) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute {
            value: owner, attr, ..
        }) = site.ast.kind(call.func)
        else {
            continue;
        };
        if site.quoted.is_none()
            && site.ast.identifier(*attr) == "extend"
            && is_named(site.ast, *owner, "__all__")
            && is_at_module_level(file, site.node)
        {
            report_all(file, *value, found);
        }
    }
}

fn written_to(ast: &Ast, statement: NodeId) -> Option<(NodeId, NodeId)> {
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind {
        let [target] = ast.list(*targets) else {
            return None;
        };
        return Some((*target, *value));
    }
    if let NodeKind::Stmt(Stmt::AugAssign {
        target,
        op: Operator::Add,
        value,
    }) = kind
    {
        return Some((*target, *value));
    }
    let NodeKind::Stmt(Stmt::AnnAssign { target, value, .. }) = kind else {
        return None;
    };
    Some((*target, (*value)?))
}

fn is_named(ast: &Ast, node: NodeId, name: &str) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name
    )
}

fn is_at_module_level(file: &FileContext<'_>, node: NodeId) -> bool {
    file.semantic.scope_of(Place::file(node)) == Some(file.semantic.module_scope())
}

fn report_all(file: &FileContext<'_>, value: NodeId, found: &mut Diagnostics) {
    let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = file.ast.kind(value)
    else {
        return;
    };
    if is_unsorted(file.ast, file.ast.list(*elts), Style::Isort) {
        found.push(file, value, "`__all__` is not sorted".to_owned());
    }
}

fn check_slots(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::Assign, NodeType::AnnAssign]) {
        let Some((target, value)) = written_to(file.ast, statement) else {
            continue;
        };
        if !is_named(file.ast, target, "__slots__") {
            continue;
        }
        let Some(class) = class_of(file, statement) else {
            continue;
        };
        if elements(file.ast, value)
            .is_some_and(|elements| is_unsorted(file.ast, &elements, Style::Natural))
        {
            let message = format!("`{class}.__slots__` is not sorted");
            found.push(file, value, message);
        }
    }
}

fn class_of(file: &FileContext<'_>, statement: NodeId) -> Option<String> {
    let scope = file.semantic.scope_of(Place::file(statement))?;
    let scope = file.semantic.scope(scope);
    if scope.kind != ScopeKind::Class {
        return None;
    }
    let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = file.ast.kind(scope.place.node) else {
        return None;
    };
    Some(file.ast.identifier(*name).into_owned())
}

fn elements(ast: &Ast, value: NodeId) -> Option<Vec<NodeId>> {
    let kind = ast.kind(value);
    if let NodeKind::Expr(Expr::Dict { keys, .. }) = kind {
        return ast.optional_list(*keys).iter().copied().collect();
    }
    let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. } | Expr::Set { elts }) =
        kind
    else {
        return None;
    };
    Some(ast.list(*elts).to_vec())
}

fn is_unsorted(ast: &Ast, elements: &[NodeId], style: Style) -> bool {
    let Some(texts) = elements
        .iter()
        .map(|element| constant_values::text(ast, *element))
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    texts
        .windows(2)
        .any(|pair| matches!(pair, [first, second] if order(style, second, first).is_lt()))
}

fn order(style: Style, left: &str, right: &str) -> Ordering {
    match style {
        Style::Natural => natural_order::compare(left, right),
        Style::Isort => category(left)
            .cmp(&category(right))
            .then_with(|| natural_order::compare(left, right)),
    }
}

fn category(name: &str) -> Category {
    if name.len() > 1 && is_cased_uppercase(name) {
        Category::Constant
    } else if name.starts_with(char::is_uppercase) {
        Category::Class
    } else {
        Category::Other
    }
}

fn is_cased_uppercase(name: &str) -> bool {
    !name.chars().any(char::is_lowercase) && name.chars().any(char::is_uppercase)
}
