use seedbed_python::{NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const JUMP_STATEMENT_IN_FINALLY: Rule = Rule {
    name: "jump-statement-in-finally",
    summary: "break, continue or return inside a finally block",
    advice: "move the jump out of the finally block",
    origin: Origin::Ruff("B012"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::Try, NodeType::TryStar]) {
        let NodeKind::Stmt(Stmt::Try { finalbody, .. } | Stmt::TryStar { finalbody, .. }) =
            file.ast.kind(statement)
        else {
            continue;
        };
        check_block(file, file.ast.list(*finalbody), found);
    }
}

fn check_block(file: &FileContext<'_>, block: &[NodeId], found: &mut Diagnostics) {
    let mut waiting: Vec<(NodeId, bool)> = block.iter().map(|node| (*node, false)).collect();
    while let Some((node, in_loop)) = waiting.pop() {
        if let Some(name) = jump(file.ast.kind(node), in_loop) {
            let message =
                format!("`{name}` inside `finally` blocks cause exceptions to be silenced");
            found.push(file, node, message);
        }
        let (lists, in_loop) = nested(file, node, in_loop);
        for list in lists {
            waiting.extend(file.ast.list(list).iter().map(|node| (*node, in_loop)));
        }
    }
}

fn nested(file: &FileContext<'_>, node: NodeId, in_loop: bool) -> (Vec<NodeList>, bool) {
    let NodeKind::Stmt(statement) = file.ast.kind(node) else {
        return (Vec::new(), in_loop);
    };
    if let Stmt::While { body, .. } | Stmt::For { body, .. } | Stmt::AsyncFor { body, .. } =
        statement
    {
        return (vec![*body], true);
    }
    if let Stmt::If { body, .. }
    | Stmt::Try { body, .. }
    | Stmt::TryStar { body, .. }
    | Stmt::With { body, .. }
    | Stmt::AsyncWith { body, .. } = statement
    {
        return (vec![*body], in_loop);
    }
    let Stmt::Match { cases, .. } = statement else {
        return (Vec::new(), in_loop);
    };
    let bodies = file.ast.list(*cases).iter().filter_map(|case| {
        let NodeKind::MatchCase(case) = file.ast.kind(*case) else {
            return None;
        };
        Some(case.body)
    });
    (bodies.collect(), in_loop)
}

fn jump(kind: &NodeKind, in_loop: bool) -> Option<&'static str> {
    if matches!(kind, NodeKind::Stmt(Stmt::Return { .. })) {
        return Some("return");
    }
    if in_loop {
        return None;
    }
    if matches!(kind, NodeKind::Stmt(Stmt::Break)) {
        return Some("break");
    }
    matches!(kind, NodeKind::Stmt(Stmt::Continue)).then_some("continue")
}
