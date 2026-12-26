use seedbed_python::{Expr, ExprContext, NodeKind};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTIPLE_STARRED_EXPRESSIONS: Rule = Rule {
    name: "multiple-starred-expressions",
    summary: "two starred targets in one assignment",
    advice: "keep one starred target",
    origin: Origin::Ruff("F622"),
    exempt_roles: &[],
    check: Check::File(check_multiple_starred_expressions),
};

fn check_multiple_starred_expressions(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Tuple, NodeType::List]) {
        let NodeKind::Expr(
            Expr::Tuple {
                elts,
                ctx: ExprContext::Store,
            }
            | Expr::List {
                elts,
                ctx: ExprContext::Store,
            },
        ) = file.ast.kind(node)
        else {
            continue;
        };
        let starred = file.ast.list(*elts).iter().filter(|element| {
            matches!(
                file.ast.kind(**element),
                NodeKind::Expr(Expr::Starred { .. })
            )
        });
        if starred.take(2).count() == 2 {
            let message = "two starred targets in one assignment";
            found.push(file, node, message.to_owned());
        }
    }
}
