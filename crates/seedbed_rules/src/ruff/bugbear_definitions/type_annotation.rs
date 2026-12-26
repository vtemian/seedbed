use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNINTENTIONAL_TYPE_ANNOTATION: Rule = Rule {
    name: "unintentional-type-annotation",
    summary: "an annotation with no value that looks like an assignment",
    advice: "use = to assign",
    origin: Origin::Ruff("B032"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kind(NodeType::AnnAssign) {
        let NodeKind::Stmt(Stmt::AnnAssign {
            target,
            value: None,
            ..
        }) = ast.kind(statement)
        else {
            continue;
        };
        let suspicious = matches!(
            ast.kind(*target),
            NodeKind::Expr(Expr::Subscript { value, .. }) if is_name(ast, *value)
        ) || matches!(
            ast.kind(*target),
            NodeKind::Expr(Expr::Attribute { value, .. }) if is_other_than_self(ast, *value)
        );
        if suspicious {
            let message = "possible unintentional type annotation: did you mean `=`?";
            found.push(file, statement, message.to_owned());
        }
    }
}

fn is_name(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { .. }))
}

fn is_other_than_self(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) != "self"
    )
}
