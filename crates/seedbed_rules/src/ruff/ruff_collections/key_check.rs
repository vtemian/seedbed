use seedbed_python::{BoolOperator, CmpOperator, Expr, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::comparable;
use crate::ruff::resolved_names;
use crate::ruff::seen_name;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_KEY_CHECK: Rule = Rule {
    name: "unnecessary-key-check",
    summary: "a key test before reading the same key",
    advice: "use dict.get",
    origin: Origin::Ruff("RUF019"),
    exempt_roles: &[],
    check: Check::File(check),
};

const EMPTY_BUILDERS: [&str; 5] = ["list", "tuple", "set", "dict", "frozenset"];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::BoolOp) {
        check_bool(file, site, found);
    }
}

fn check_bool(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let Some((object, key)) = guarded_read(ast, site.node) else {
        return;
    };
    if is_boolean_test(file, site)
        && !has_side_effect(file, site, object)
        && !has_side_effect(file, site, key)
    {
        let message = "read the key with dict.get instead of testing for it first".to_owned();
        found.push_range(&file.place, site.range(site.node), message);
    }
}

fn guarded_read(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId)> {
    let NodeKind::Expr(Expr::BoolOp {
        op: BoolOperator::And,
        values,
    }) = ast.kind(node)
    else {
        return None;
    };
    let [test, read] = ast.list(*values) else {
        return None;
    };
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(*test)
    else {
        return None;
    };
    let ([CmpOperator::In], [object]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return None;
    };
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(*read) else {
        return None;
    };
    let is_same = comparable::same(ast, *object, *value) && comparable::same(ast, *left, *slice);
    is_same.then_some((*object, *left))
}

fn is_boolean_test(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let ast = site.ast;
    let mut child = site.node;
    while let Some(parent) = ast.parent(child) {
        let kind = ast.kind(parent);
        if matches!(
            kind,
            NodeKind::Expr(Expr::UnaryOp {
                op: UnaryOperator::Not,
                ..
            })
        ) {
            return true;
        }
        if !matches!(kind, NodeKind::Expr(Expr::BoolOp { .. })) {
            return is_tested(file, site, (parent, child));
        }
        child = parent;
    }
    false
}

fn is_tested(file: &FileContext<'_>, site: Site<'_>, (parent, child): (NodeId, NodeId)) -> bool {
    let ast = site.ast;
    let field = ast.field(child);
    let kind = ast.kind(parent);
    if matches!(
        kind,
        NodeKind::Stmt(Stmt::If { .. } | Stmt::While { .. } | Stmt::Assert { .. })
            | NodeKind::Expr(Expr::IfExp { .. })
    ) {
        return field == Some(Field::Test);
    }
    if matches!(kind, NodeKind::MatchCase(_)) {
        return field == Some(Field::Guard);
    }
    if matches!(kind, NodeKind::Comprehension(_)) {
        return field == Some(Field::Ifs);
    }
    call_arguments::call(ast, parent).is_some_and(|call| {
        call.args.first().is_some_and(|first| first.0 == child.0)
            && resolved_names::is_builtin_named(file, site.place(call.func), "bool")
    })
}

fn has_side_effect(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    let ast = site.ast;
    let mut waiting = vec![node];
    while let Some(next) = waiting.pop() {
        if acts(file, site, next) {
            return true;
        }
        waiting.extend(ast.children(next));
    }
    false
}

fn acts(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    let ast = site.ast;
    if let Some(call) = call_arguments::call(ast, node) {
        let is_empty = call.args.is_empty() && call.keywords.is_empty();
        return !is_empty || !builds_empty(file, site, call.func);
    }
    if let NodeKind::Expr(Expr::BinOp { left, right, .. }) = ast.kind(node) {
        return !is_safe_operand(ast, *left) || !is_safe_operand(ast, *right);
    }
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::NamedExpr { .. }
                | Expr::Await { .. }
                | Expr::DictComp { .. }
                | Expr::GeneratorExp { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::Subscript { .. }
                | Expr::Yield { .. }
                | Expr::YieldFrom { .. }
        )
    )
}

fn builds_empty(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(func) else {
        return false;
    };
    EMPTY_BUILDERS.contains(&&*site.ast.identifier(*id))
        && seen_name::is_builtin(file, site.place(func))
}

fn is_safe_operand(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(
            Expr::Constant { .. }
                | Expr::JoinedStr { .. }
                | Expr::List { .. }
                | Expr::Tuple { .. }
                | Expr::Set { .. }
                | Expr::Dict { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::DictComp { .. }
        )
    )
}
