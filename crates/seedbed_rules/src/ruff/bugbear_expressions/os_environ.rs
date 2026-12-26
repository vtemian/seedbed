use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ASSIGNMENT_TO_OS_ENVIRON: Rule = Rule {
    name: "assignment-to-os-environ",
    summary: "an assignment to os.environ",
    advice: "change the mapping in place with os.environ.clear() and update()",
    origin: Origin::Ruff("B003"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kind(NodeType::Assign) {
        let NodeKind::Stmt(Stmt::Assign { targets, .. }) = file.ast.kind(statement) else {
            continue;
        };
        let [target] = file.ast.list(*targets) else {
            continue;
        };
        if is_os_environ(file.ast, *target) {
            let message = "assigning to `os.environ` doesn't clear the environment";
            found.push(file, *target, message.to_owned());
        }
    }
}

fn is_os_environ(ast: &Ast, target: NodeId) -> bool {
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(target) else {
        return false;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
        return false;
    };
    ast.identifier(*attr) == "environ" && ast.identifier(*id) == "os"
}
