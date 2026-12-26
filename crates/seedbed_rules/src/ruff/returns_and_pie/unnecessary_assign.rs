use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{BindingId, BindingKind, Place, ScopeId, SymbolId, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::returns_and_pie::function::{self, Surveys};
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_ASSIGN: Rule = Rule {
    name: "unnecessary-assign",
    summary: "an assignment only to return the name",
    advice: "return the value directly",
    origin: Origin::Ruff("RET504"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let mut surveys = Surveys::default();
    let mut captured = None;
    for node in ast.of_kind(NodeType::Return) {
        let NodeKind::Stmt(Stmt::Return { value: Some(value) }) = ast.kind(node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
            continue;
        };
        let name = ast.identifier(*id);
        if !follows_assignment(file, node, &name) {
            continue;
        }
        let Some(owner) = ast.enclosing_function(node) else {
            continue;
        };
        let is_needed = surveys.of(ast, owner).is_none_or(|facts| {
            !facts.has_result
                || facts.annotations.contains(&name)
                || facts.non_locals.contains(&name)
        });
        if is_needed {
            continue;
        }
        let Some((scope, symbol)) = symbol_of(file, node, &name) else {
            continue;
        };
        if is_read_in_finally(file, (owner, node), symbol) {
            continue;
        }
        let captured = captured.get_or_insert_with(|| read_from_inner_scopes(file));
        let last = last_binding(file, scope, symbol);
        if last.is_some_and(|last| is_captured(file, captured, last)) {
            continue;
        }
        let message = format!("unnecessary assignment to {name} before return");
        found.push_range(&file.place, ast.range(*value), message);
    }
}

fn follows_assignment(file: &FileContext<'_>, node: NodeId, name: &str) -> bool {
    let ast = file.ast;
    let Some(position) = function::position(ast, node) else {
        return false;
    };
    let Some(before) = position.index.checked_sub(1) else {
        return false;
    };
    let mut previous = position.statements[before];
    if let NodeKind::Stmt(Stmt::With { items, body, .. } | Stmt::AsyncWith { items, body, .. }) =
        ast.kind(previous)
    {
        let Some(last) = ast.list(*body).last() else {
            return false;
        };
        if ast.list(*items).iter().any(|item| suppresses(file, *item)) {
            return false;
        }
        previous = *last;
    }
    assigns(ast, previous, name)
}

fn assigns(ast: &Ast, statement: NodeId, name: &str) -> bool {
    let NodeKind::Stmt(Stmt::Assign { targets, .. }) = ast.kind(statement) else {
        return false;
    };
    let [target] = ast.list(*targets) else {
        return false;
    };
    matches!(
        ast.kind(*target),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == name
    )
}

fn suppresses(file: &FileContext<'_>, item: NodeId) -> bool {
    let NodeKind::WithItem(item) = file.ast.kind(item) else {
        return false;
    };
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(item.context_expr) else {
        return false;
    };
    seen_name::is_any(file, Place::file(*func), &["contextlib.suppress"])
}

fn symbol_of(file: &FileContext<'_>, node: NodeId, name: &str) -> Option<(ScopeId, SymbolId)> {
    let scope = file.semantic.scope_of(Place::file(node))?;
    let symbol = file.semantic.symbol_named(scope, name)?;
    Some((scope, symbol))
}

fn read_from_inner_scopes(file: &FileContext<'_>) -> HashSet<BindingId> {
    let semantic = file.semantic;
    let targets = binding_facts::linear(file).targets();
    let references = semantic.references().zip(targets);
    references
        .filter_map(|((_, reference), target)| {
            let Target::Binding(id) = *target else {
                return None;
            };
            (semantic.binding(id).written_in != reference.scope).then_some(id)
        })
        .collect()
}

fn last_binding(file: &FileContext<'_>, scope: ScopeId, symbol: SymbolId) -> Option<BindingId> {
    let finals = binding_facts::linear(file).finals();
    let bindings = file.semantic.symbol(symbol).bindings.iter().rev();
    bindings.copied().find(|id| {
        file.semantic.binding(*id).written_in == scope && finals.binary_search(id).is_ok()
    })
}

fn is_captured(file: &FileContext<'_>, captured: &HashSet<BindingId>, last: BindingId) -> bool {
    let linear = binding_facts::linear(file);
    let mut next = Some(last);
    while let Some(id) = next {
        if captured.contains(&id) {
            return true;
        }
        next = linear.previous(id).filter(|id| {
            !matches!(
                file.semantic.binding(*id).kind,
                BindingKind::Deletion | BindingKind::HandlerEnd
            )
        });
    }
    false
}

fn is_read_in_finally(
    file: &FileContext<'_>,
    (owner, node): (NodeId, NodeId),
    symbol: SymbolId,
) -> bool {
    let finals = enclosing_finally(file.ast, owner, node);
    if finals.is_empty() {
        return false;
    }
    let semantic = file.semantic;
    semantic.symbol(symbol).references.iter().any(|id| {
        let reference = semantic.reference(*id).range;
        finals
            .iter()
            .any(|range| range.start <= reference.start && reference.end <= range.end)
    })
}

fn enclosing_finally(ast: &Ast, owner: NodeId, node: NodeId) -> Vec<TextRange> {
    let returned = ast.range(node);
    let mut found = Vec::new();
    let mut parent = function::parent_statement(ast, node);
    while let Some(statement) = parent.filter(|statement| statement.0 != owner.0) {
        if let NodeKind::Stmt(Stmt::Try { finalbody, .. } | Stmt::TryStar { finalbody, .. }) =
            ast.kind(statement)
            && let (Some(first), Some(last)) =
                (ast.list(*finalbody).first(), ast.list(*finalbody).last())
        {
            let range = TextRange {
                start: ast.range(*first).start,
                end: ast.range(*last).end,
            };
            if returned.start < range.start || returned.end > range.end {
                found.push(range);
            }
        }
        parent = function::parent_statement(ast, statement);
    }
    found
}
