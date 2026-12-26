use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::Ast;
use seedbed_python_semantic::BindingId;

use super::loops::{self, Loop};
use super::raises;
use super::targets;
use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::reached_binding;
use crate::ruff::sites::Site;
use crate::ruff::typed_bindings::{self, Wanted};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MANUAL_LIST_COPY: Rule = Rule {
    name: "manual-list-copy",
    summary: "a loop copies items into a list one by one",
    advice: "use list() or list.copy()",
    origin: Origin::Ruff("PERF402"),
    exempt_roles: &[],
    check: Check::File(check_copy),
};

pub(super) const MANUAL_LIST_COMPREHENSION: Rule = Rule {
    name: "manual-list-comprehension",
    summary: "a loop builds a list by appending",
    advice: "use a list comprehension or list.extend",
    origin: Origin::Ruff("PERF401"),
    exempt_roles: &[],
    check: Check::File(check_list),
};

pub(super) const MANUAL_DICT_COMPREHENSION: Rule = Rule {
    name: "manual-dict-comprehension",
    summary: "a loop fills a dict item by item",
    advice: "use a dict comprehension or dict.update",
    origin: Origin::Ruff("PERF403"),
    exempt_roles: &[],
    check: Check::File(check_dict),
};

struct Append<'ast> {
    call: NodeId,
    object: NodeId,
    method: std::borrow::Cow<'ast, str>,
    arg: NodeId,
}

fn guarded(ast: &Ast, body: &[NodeId]) -> Option<(NodeId, Option<NodeId>)> {
    let [only] = body else {
        return None;
    };
    let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(*only) else {
        return Some((*only, None));
    };
    let [inner] = ast.list(*body) else {
        return None;
    };
    ast.list(*orelse)
        .is_empty()
        .then_some((*inner, Some(*test)))
}

fn appended(ast: &Ast, statement: NodeId) -> Option<Append<'_>> {
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
        return None;
    };
    let call = call_arguments::call(ast, *value)?;
    let ([arg], []) = (call.args, call.keywords) else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute {
        value: object,
        attr,
        ..
    }) = ast.kind(call.func)
    else {
        return None;
    };
    Some(Append {
        call: *value,
        object: *object,
        method: ast.identifier(*attr),
        arg: *arg,
    })
}

fn name_of(ast: &Ast, node: NodeId) -> Option<std::borrow::Cow<'_, str>> {
    if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) {
        return Some(ast.identifier(*id));
    }
    None
}

fn holds(ast: &Ast, root: NodeId, wanted: impl Fn(NodeId) -> bool) -> bool {
    let mut waiting = vec![root];
    while let Some(node) = waiting.pop() {
        if wanted(node) {
            return true;
        }
        waiting.extend(ast.children(node));
    }
    false
}

fn mentions(ast: &Ast, root: NodeId, name: &str) -> bool {
    holds(ast, root, |node| {
        name_of(ast, node).is_some_and(|found| found == name)
    })
}

fn is_walrus(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::NamedExpr { .. }))
}

fn built_on(
    file: &FileContext<'_>,
    site: Site<'_>,
    (name, container): (NodeId, Wanted),
) -> Option<BindingId> {
    let id = reached_binding::only(file, site.place(name))?;
    typed_bindings::is_of(file, site.place(name), file.semantic.binding(id), container)
        .then_some(id)
}

fn check_copy(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in loops::loops(file) {
        let ast = site.ast;
        let Some(target) = name_of(ast, parts.target).filter(|_| !parts.is_async) else {
            continue;
        };
        let [only] = parts.body else {
            continue;
        };
        let Some(append) = appended(ast, *only) else {
            continue;
        };
        let is_copy = matches!(&*append.method, "append" | "insert")
            && name_of(ast, append.arg).is_some_and(|arg| arg == target)
            && !mentions(ast, append.object, &target);
        if is_copy
            && name_of(ast, append.object).is_some()
            && built_on(file, site, (append.object, Wanted::List)).is_some()
        {
            let message = "use `list` or `list.copy` to create a copy of a list";
            found.push_range(&file.place, site.range(append.call), message.to_owned());
        }
    }
}

fn check_list(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in loops::loops(file) {
        check_appending(file, (site, parts), found);
    }
}

fn check_appending(
    file: &FileContext<'_>,
    (site, parts): (Site<'_>, Loop<'_>),
    found: &mut Diagnostics,
) {
    let ast = site.ast;
    let Some(target) = name_of(ast, parts.target) else {
        return;
    };
    let Some((statement, test)) = guarded(ast, parts.body) else {
        return;
    };
    let Some(append) = appended(ast, statement) else {
        return;
    };
    let Some(list) = name_of(ast, append.object) else {
        return;
    };
    let is_copy = !parts.is_async
        && test.is_none()
        && name_of(ast, append.arg).is_some_and(|arg| arg == target);
    if append.method != "append"
        || is_copy
        || holds(ast, parts.iter, |node| is_walrus(ast, node))
        || mentions(ast, append.arg, &list)
    {
        return;
    }
    let Some(binding) = built_on(file, site, (append.object, Wanted::List)) else {
        return;
    };
    if test.is_some_and(|test| mentions(ast, test, &list))
        || is_needed_after(file, site, (parts.target, parts.target))
    {
        return;
    }
    let is_whole = starts_empty(file, site, (binding, Wanted::List));
    let message = match (is_whole, parts.is_async) {
        (true, false) => "use a list comprehension to create a transformed list",
        (true, true) => "use an async list comprehension to create a transformed list",
        (false, false) => "use `list.extend` to create a transformed list",
        (false, true) => {
            "use `list.extend` with an async comprehension to create a transformed list"
        }
    };
    found.push_range(&file.place, site.range(append.call), message.to_owned());
}

fn is_needed_after(
    file: &FileContext<'_>,
    site: Site<'_>,
    (name, target): (NodeId, NodeId),
) -> bool {
    let semantic = file.semantic;
    let Some((symbol, id)) = targets::binding_of(file, site, name) else {
        return true;
    };
    let binding = semantic.binding(id);
    if binding.scope != binding.written_in {
        return true;
    }
    let end = site
        .ast
        .parent(target)
        .map_or(0, |parent| site.ast.range(parent).end);
    let last = symbol
        .bindings
        .iter()
        .map(|other| semantic.binding(*other).range.start)
        .max();
    let mut others: Vec<usize> = symbol
        .bindings
        .iter()
        .map(|other| semantic.binding(*other).range.start)
        .filter(|start| *start > binding.range.start)
        .collect();
    others.sort_unstable();
    symbol.references.iter().any(|reference| {
        let reference = semantic.reference(*reference);
        if reference.range.start <= end {
            return false;
        }
        if targets::runs_later(file, reference.scope, binding.written_in) {
            return last == Some(binding.range.start);
        }
        others
            .first()
            .is_none_or(|next| *next >= reference.range.start)
    })
}

fn starts_empty(
    file: &FileContext<'_>,
    site: Site<'_>,
    (id, container): (BindingId, Wanted),
) -> bool {
    let ast = file.ast;
    let binding = file.semantic.binding(id);
    let Some(statement) = ast.enclosing_statement(binding.place.node) else {
        return false;
    };
    let Some(owner) = ast.enclosing_statement(site.node) else {
        return false;
    };
    let kind = ast.kind(statement);
    let value = if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind {
        (ast.list(*targets).len() == 1).then_some(*value)
    } else if let NodeKind::Stmt(Stmt::AnnAssign { value, .. }) = kind {
        *value
    } else {
        None
    };
    let is_empty = value.is_some_and(|value| is_empty_container(file, value, container));
    let end = ast.range(statement).end;
    let start = ast.range(owner).start;
    let is_read_between = file
        .semantic
        .symbol_named(binding.scope, file.semantic.name(binding.name))
        .is_some_and(|symbol| {
            file.semantic
                .symbol(symbol)
                .references
                .iter()
                .any(|reference| {
                    let at = file.semantic.reference(*reference).range.start;
                    end <= at && at < start
                })
        });
    is_empty
        && ast.parent(statement).map(|parent| parent.0) == ast.parent(owner).map(|up| up.0)
        && !is_read_between
}

fn is_empty_container(file: &FileContext<'_>, value: NodeId, container: Wanted) -> bool {
    let ast = file.ast;
    match (container, ast.kind(value)) {
        (Wanted::List, NodeKind::Expr(Expr::List { elts, .. })) => ast.list(*elts).is_empty(),
        (Wanted::Dict, NodeKind::Expr(Expr::Dict { keys, .. })) => {
            ast.optional_list(*keys).is_empty()
        }
        _ => false,
    }
}

fn check_dict(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in loops::loops(file) {
        check_filling(file, (site, parts), found);
    }
}

fn check_filling(
    file: &FileContext<'_>,
    (site, parts): (Site<'_>, Loop<'_>),
    found: &mut Diagnostics,
) {
    let ast = site.ast;
    let Some((statement, test)) = guarded(ast, parts.body) else {
        return;
    };
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(statement) else {
        return;
    };
    let [only] = ast.list(*targets) else {
        return;
    };
    let NodeKind::Expr(Expr::Subscript {
        value: object,
        slice,
        ..
    }) = ast.kind(*only)
    else {
        return;
    };
    let is_item_pair = pairs_target(ast, parts.target, (*slice, *value));
    if !is_item_pair
        || holds(ast, parts.iter, |node| is_walrus(ast, node))
        || has_later_reads(file, site, parts.target)
    {
        return;
    }
    let Some(dict) = name_of(ast, *object) else {
        return;
    };
    if built_on(file, site, (*object, Wanted::Dict)).is_none()
        || test.is_some_and(|test| mentions(ast, test, &dict))
    {
        return;
    }
    let article = if parts.is_async { "an async" } else { "a" };
    let message = format!("use a dictionary comprehension instead of {article} for-loop");
    found.push_range(&file.place, site.range(statement), message);
}

fn pairs_target(ast: &Ast, target: NodeId, (key, value): (NodeId, NodeId)) -> bool {
    let kind = ast.kind(target);
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = kind {
        let elts = ast.list(*elts);
        return [key, value]
            .into_iter()
            .all(|part| elts.iter().any(|elt| raises::is_same(ast, part, *elt)));
    }
    matches!(kind, NodeKind::Expr(Expr::Name { .. }))
        && raises::is_same(ast, key, target)
        && raises::is_same(ast, value, target)
}

fn has_later_reads(file: &FileContext<'_>, site: Site<'_>, target: NodeId) -> bool {
    let ast = site.ast;
    let mut waiting = vec![target];
    while let Some(node) = waiting.pop() {
        if matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. })) {
            if is_needed_after(file, site, (node, target)) {
                return true;
            }
        } else {
            waiting.extend(ast.children(node));
        }
    }
    false
}
