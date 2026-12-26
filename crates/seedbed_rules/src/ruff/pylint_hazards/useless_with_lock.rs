use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::pylint_hazards::calls;
use crate::ruff::trees;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;
pub(super) const USELESS_WITH_LOCK: Rule = Rule {
    name: "useless-with-lock",
    summary: "a lock created directly in a with statement",
    advice: "create the lock once and share it",
    origin: Origin::Ruff("PLW2101"),
    exempt_roles: &[],
    check: Check::File(check),
};

const LOCKS: &[&str] = &[
    "threading.Lock",
    "threading.RLock",
    "threading.Condition",
    "threading.Semaphore",
    "threading.BoundedSemaphore",
];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::With, NodeType::AsyncWith];
    for statement in file.ast.of_kinds(&kinds) {
        check_statement(file, statement, found);
    }
}

fn check_statement(file: &FileContext<'_>, statement: NodeId, found: &mut Diagnostics) {
    let NodeKind::Stmt(Stmt::With { items, .. } | Stmt::AsyncWith { items, .. }) =
        file.ast.kind(statement)
    else {
        return;
    };
    let Some(tree) = trees::with_quoted(file).next() else {
        return;
    };
    for item in file.ast.list(*items) {
        let NodeKind::WithItem(item) = file.ast.kind(*item) else {
            continue;
        };
        let context = item.context_expr;
        if call_arguments::call(file.ast, context).is_none() {
            continue;
        }
        let path = calls::path(file, tree, context);
        if !path.is_some_and(|path| LOCKS.contains(&path.as_str())) {
            return;
        }
        let message = "threading lock created in a `with` statement has no effect".to_owned();
        found.push(file, context, message);
    }
}
