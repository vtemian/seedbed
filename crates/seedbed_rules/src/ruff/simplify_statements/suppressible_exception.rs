use seedbed_project::PythonVersion;
use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SUPPRESSIBLE_EXCEPTION: Rule = Rule {
    name: "suppressible-exception",
    summary: "a try whose only handler does nothing",
    advice: "use contextlib.suppress",
    origin: Origin::Ruff("SIM105"),
    exempt_roles: &[],
    check: Check::File(check),
};

const FIRST_WITH_GROUPS: PythonVersion = PythonVersion {
    major: 3,
    minor: 12,
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let is_old = file
        .config
        .target
        .is_some_and(|target| target < FIRST_WITH_GROUPS);
    for node in file.ast.of_kinds(&[NodeType::Try, NodeType::TryStar]) {
        let is_group = matches!(file.ast.kind(node), NodeKind::Stmt(Stmt::TryStar { .. }));
        if !(is_group && is_old) && is_suppressible(file.ast, node) {
            let message = "use contextlib.suppress instead of try, except and pass";
            found.push(file, node, message.to_owned());
        }
    }
}

fn is_suppressible(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Stmt(
        Stmt::Try {
            body,
            handlers,
            orelse,
            finalbody,
        }
        | Stmt::TryStar {
            body,
            handlers,
            orelse,
            finalbody,
        },
    ) = ast.kind(node)
    else {
        return false;
    };
    let ([only], [handler]) = (ast.list(*body), ast.list(*handlers)) else {
        return false;
    };
    orelse.len == 0 && finalbody.len == 0 && is_simple(ast, *only) && ignores(ast, *handler)
}

fn is_simple(ast: &Ast, statement: NodeId) -> bool {
    matches!(
        ast.kind(statement),
        NodeKind::Stmt(
            Stmt::Delete { .. }
                | Stmt::Assign { .. }
                | Stmt::AugAssign { .. }
                | Stmt::AnnAssign { .. }
                | Stmt::Assert { .. }
                | Stmt::Import { .. }
                | Stmt::ImportFrom { .. }
                | Stmt::Expr { .. }
                | Stmt::Pass
        )
    )
}

fn ignores(ast: &Ast, handler: NodeId) -> bool {
    let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, body, .. }) =
        ast.kind(handler)
    else {
        return false;
    };
    let [only] = ast.list(*body) else {
        return false;
    };
    let does_nothing = matches!(ast.kind(*only), NodeKind::Stmt(Stmt::Pass))
        || matches!(
            ast.kind(*only),
            NodeKind::Stmt(Stmt::Expr { value })
                if matches!(ast.constant(*value), Some(Constant::Ellipsis))
        );
    does_nothing && type_.is_none_or(|caught| are_names(ast, caught))
}

fn are_names(ast: &Ast, caught: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(caught) {
        return ast.list(*elts).iter().all(|name| is_dotted(ast, *name));
    }
    is_dotted(ast, caught)
}

fn is_dotted(ast: &Ast, mut node: NodeId) -> bool {
    while let NodeKind::Expr(Expr::Attribute { value, .. }) = ast.kind(node) {
        node = *value;
    }
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. }))
}
