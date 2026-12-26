use seedbed_python::NodeId;
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::if_chain::{self, Branch};
use crate::ruff::{comment_spans, comparable};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IF_WITH_SAME_ARMS: Rule = Rule {
    name: "if-with-same-arms",
    summary: "neighbouring branches with the same body",
    advice: "join the conditions with or",
    origin: Origin::Ruff("SIM114"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for node in ast.of_kind(NodeType::If) {
        if if_chain::is_elif(ast, node) {
            continue;
        }
        let Some(chain) = if_chain::read(ast, node) else {
            continue;
        };
        for pair in chain.branches.windows(2) {
            if let [current, following] = pair
                && is_same_arm(ast, current, following)
            {
                let message = "join the conditions of these branches with or";
                found.push(file, current.node, message.to_owned());
            }
        }
    }
}

fn is_same_arm(ast: &Ast, current: &Branch<'_>, following: &Branch<'_>) -> bool {
    comparable::same_lists(ast, current.body, following.body)
        && comments(ast, current).eq(comments(ast, following))
}

fn comments<'ast>(ast: &'ast Ast, branch: &Branch<'_>) -> impl Iterator<Item = &'ast str> {
    let start = comment_spans::line_end(ast, ast.range(branch.test).end);
    let end = comment_spans::line_end(ast, end_of(ast, branch.node, branch.body));
    comment_spans::comments_between(ast, start, end)
}

fn end_of(ast: &Ast, node: NodeId, body: &[NodeId]) -> usize {
    ast.range(body.last().copied().unwrap_or(node)).end
}
