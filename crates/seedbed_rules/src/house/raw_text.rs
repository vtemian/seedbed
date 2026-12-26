use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind};

use crate::run::FileContext;

const EXTERNAL: [&str; 6] = ["output", "text", "error", "body", "stdout", "stderr"];
const PASSING: [&str; 4] = ["str", "repr", "format", "ascii"];
const SAFE_CALLS: [&str; 2] = ["excerpt", "len"];

pub(super) type Tainted<'run> = HashSet<Cow<'run, str>>;

pub(super) fn last_part<'run>(file: &FileContext<'run>, node: NodeId) -> Cow<'run, str> {
    if let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node) {
        return file.ast.identifier(*id);
    }
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = file.ast.kind(node) {
        return file.ast.identifier(*attr);
    }
    Cow::Borrowed("")
}

pub(super) fn is_raw(file: &FileContext<'_>, value: NodeId, tainted: &Tainted<'_>) -> bool {
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        match file.ast.kind(node) {
            NodeKind::Expr(Expr::Name { id, .. }) => {
                let name = file.ast.identifier(*id);
                if is_external(&name) || tainted.contains(&*file.ast.identifier(*id)) {
                    return true;
                }
            }
            NodeKind::Expr(Expr::Attribute { attr, .. }) => {
                if is_external(&file.ast.identifier(*attr)) {
                    return true;
                }
            }
            NodeKind::Expr(Expr::Call { func, args, .. }) => {
                add_passed(file, *func, file.ast.list(*args), &mut waiting);
            }
            NodeKind::Expr(kind) => add_parts(file, node, kind, &mut waiting),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_)
            | NodeKind::Comprehension(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_) => {}
        }
    }
    false
}

fn is_external(name: &str) -> bool {
    EXTERNAL.iter().any(|word| {
        name.strip_suffix(word)
            .is_some_and(|rest| rest.is_empty() || rest.ends_with('_'))
    })
}

fn add_passed(file: &FileContext<'_>, func: NodeId, args: &[NodeId], waiting: &mut Vec<NodeId>) {
    let name = last_part(file, func);
    if SAFE_CALLS.contains(&name.as_ref()) {
        return;
    }
    let kind = file.ast.kind(func);
    if matches!(kind, NodeKind::Expr(Expr::Name { .. })) && !PASSING.contains(&name.as_ref()) {
        return;
    }
    if let NodeKind::Expr(Expr::Attribute { value, .. }) = kind {
        waiting.push(*value);
    }
    waiting.extend(args);
}

fn add_parts(file: &FileContext<'_>, node: NodeId, kind: &Expr, waiting: &mut Vec<NodeId>) {
    match kind {
        Expr::JoinedStr { .. } | Expr::TemplateStr { .. } => {
            waiting.extend(file.ast.children(node));
        }
        Expr::FormattedValue { value, .. }
        | Expr::Interpolation { value, .. }
        | Expr::Subscript { value, .. }
        | Expr::Starred { value, .. }
        | Expr::NamedExpr { value, .. } => waiting.push(*value),
        Expr::BinOp { left, right, .. } => waiting.extend([*left, *right]),
        Expr::BoolOp { values, .. } | Expr::Dict { values, .. } => {
            waiting.extend(file.ast.list(*values));
        }
        Expr::Tuple { elts, .. } | Expr::List { elts, .. } | Expr::Set { elts } => {
            waiting.extend(file.ast.list(*elts));
        }
        Expr::IfExp { body, orelse, .. } => waiting.extend([*body, *orelse]),
        Expr::UnaryOp { .. }
        | Expr::Lambda { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::DictComp { .. }
        | Expr::GeneratorExp { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Compare { .. }
        | Expr::Call { .. }
        | Expr::Constant { .. }
        | Expr::Attribute { .. }
        | Expr::Name { .. }
        | Expr::Slice { .. } => {}
    }
}
