use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use super::shared::{self, Call};
use crate::diagnostic::Diagnostics;
use crate::ruff::sites;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

type Argument = fn(&Ast, &Call<'_>, &str) -> Option<NodeId>;

type Message = fn(&Ast, NodeId) -> Option<&'static str>;

pub(super) const UNNECESSARY_LIST_COMPREHENSION_SET: Rule = Rule {
    name: "unnecessary-list-comprehension-set",
    summary: "a list comprehension passed to set()",
    advice: "write a set comprehension",
    origin: Origin::Ruff("C403"),
    exempt_roles: &[],
    check: Check::File(check_comprehension_set),
};

pub(super) const UNNECESSARY_LIST_COMPREHENSION_DICT: Rule = Rule {
    name: "unnecessary-list-comprehension-dict",
    summary: "a list comprehension of pairs passed to dict()",
    advice: "write a dict comprehension",
    origin: Origin::Ruff("C404"),
    exempt_roles: &[],
    check: Check::File(check_comprehension_dict),
};

pub(super) const UNNECESSARY_LITERAL_SET: Rule = Rule {
    name: "unnecessary-literal-set",
    summary: "a list or tuple literal passed to set()",
    advice: "write a set literal",
    origin: Origin::Ruff("C405"),
    exempt_roles: &[],
    check: Check::File(check_literal_set),
};

pub(super) const UNNECESSARY_LITERAL_DICT: Rule = Rule {
    name: "unnecessary-literal-dict",
    summary: "a list or tuple of pairs passed to dict()",
    advice: "write a dict literal",
    origin: Origin::Ruff("C406"),
    exempt_roles: &[],
    check: Check::File(check_literal_dict),
};

pub(super) const UNNECESSARY_LITERAL_WITHIN_TUPLE_CALL: Rule = Rule {
    name: "unnecessary-literal-within-tuple-call",
    summary: "a list or tuple literal passed to tuple()",
    advice: "write a tuple literal",
    origin: Origin::Ruff("C409"),
    exempt_roles: &[],
    check: Check::File(check_within_tuple),
};

pub(super) const UNNECESSARY_LITERAL_WITHIN_LIST_CALL: Rule = Rule {
    name: "unnecessary-literal-within-list-call",
    summary: "a list or tuple literal passed to list()",
    advice: "write a list literal",
    origin: Origin::Ruff("C410"),
    exempt_roles: &[],
    check: Check::File(check_within_list),
};

pub(super) const UNNECESSARY_LIST_CALL: Rule = Rule {
    name: "unnecessary-list-call",
    summary: "list() around a list comprehension",
    advice: "drop the call to list()",
    origin: Origin::Ruff("C411"),
    exempt_roles: &[],
    check: Check::File(check_list_call),
};

pub(super) const UNNECESSARY_LITERAL_WITHIN_DICT_CALL: Rule = Rule {
    name: "unnecessary-literal-within-dict-call",
    summary: "a dict literal or comprehension passed to dict()",
    advice: "drop the call to dict()",
    origin: Origin::Ruff("C418"),
    exempt_roles: &[],
    check: Check::File(check_within_dict),
};

fn check_wrapped(
    file: &FileContext<'_>,
    (name, argument): (&str, Argument),
    message: Message,
    found: &mut Diagnostics,
) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = shared::call(site.ast, site.node) else {
            continue;
        };
        let Some(wrapped) = argument(site.ast, &call, name) else {
            continue;
        };
        let Some(message) = message(site.ast, wrapped) else {
            continue;
        };
        if shared::builtin_is_visible(file, site, call.func, name) {
            found.push_range(&file.place, site.range(site.node), message.to_owned());
        }
    }
}

fn check_comprehension_set(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("set", shared::lone_argument), list_for_set, found);
}

fn check_comprehension_dict(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("dict", shared::lone_argument), list_for_dict, found);
}

fn check_literal_set(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("set", shared::lone_argument), literal_for_set, found);
}

fn check_literal_dict(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(
        file,
        ("dict", shared::lone_argument),
        literal_for_dict,
        found,
    );
}

fn check_within_tuple(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("tuple", shared::lone_argument), within_tuple, found);
}

fn check_within_list(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("list", shared::first_argument), within_list, found);
}

fn check_list_call(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("list", shared::first_argument), list_in_list, found);
}

fn check_within_dict(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_wrapped(file, ("dict", shared::first_argument), within_dict, found);
}

fn elements(ast: &Ast, node: NodeId) -> Option<(bool, &[NodeId])> {
    if let NodeKind::Expr(Expr::List { elts, .. }) = ast.kind(node) {
        return Some((true, ast.list(*elts)));
    }
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) else {
        return None;
    };
    Some((false, ast.list(*elts)))
}

fn is_pair(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Tuple { elts, .. }) if ast.list(*elts).len() == 2
    )
}

fn is_list_comprehension(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::ListComp { .. }))
}

fn list_for_set(ast: &Ast, node: NodeId) -> Option<&'static str> {
    is_list_comprehension(ast, node)
        .then_some("unnecessary list comprehension (rewrite as a set comprehension)")
}

fn list_for_dict(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let NodeKind::Expr(Expr::ListComp { elt, .. }) = ast.kind(node) else {
        return None;
    };
    is_pair(ast, *elt).then_some("unnecessary list comprehension (rewrite as a dict comprehension)")
}

fn literal_for_set(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let (is_list, _) = elements(ast, node)?;
    Some(if is_list {
        "unnecessary list literal (rewrite as a set literal)"
    } else {
        "unnecessary tuple literal (rewrite as a set literal)"
    })
}

fn literal_for_dict(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let (is_list, elements) = elements(ast, node)?;
    if !elements.iter().all(|element| is_pair(ast, *element)) {
        return None;
    }
    Some(if is_list {
        "unnecessary list literal (rewrite as a dict literal)"
    } else {
        "unnecessary tuple literal (rewrite as a dict literal)"
    })
}

fn within_tuple(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let (is_list, _) = elements(ast, node)?;
    Some(if is_list {
        "unnecessary list literal passed to `tuple()` (rewrite as a tuple literal)"
    } else {
        "unnecessary tuple literal passed to `tuple()` (remove the outer call to `tuple()`)"
    })
}

fn within_list(ast: &Ast, node: NodeId) -> Option<&'static str> {
    let (is_list, _) = elements(ast, node)?;
    Some(if is_list {
        "unnecessary list literal passed to `list()` (remove the outer call to `list()`)"
    } else {
        "unnecessary tuple literal passed to `list()` (rewrite as a single list literal)"
    })
}

fn list_in_list(ast: &Ast, node: NodeId) -> Option<&'static str> {
    is_list_comprehension(ast, node)
        .then_some("unnecessary `list()` call (remove the outer call to `list()`)")
}

fn within_dict(ast: &Ast, node: NodeId) -> Option<&'static str> {
    if let NodeKind::Expr(Expr::Dict { .. }) = ast.kind(node) {
        return Some(
            "unnecessary dict literal passed to `dict()` (remove the outer call to `dict()`)",
        );
    }
    matches!(ast.kind(node), NodeKind::Expr(Expr::DictComp { .. })).then_some(
        "unnecessary dict comprehension passed to `dict()` (remove the outer call to `dict()`)",
    )
}
