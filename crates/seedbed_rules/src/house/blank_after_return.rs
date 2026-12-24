use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::house::spacing::starts_on_next_line;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const BLANK_AFTER_RETURN: Rule = Rule {
    name: "blank-after-return",
    summary: "no blank line after a statement that ends by returning",
    advice: "leave one blank line after a block that ends by returning",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let exits = exits(file.ast);
    let blocks = file.ast.nodes().flat_map(|node| file.ast.blocks(node));
    for block in blocks {
        for pair in block.statements.windows(2) {
            check_pair(file, &exits, (pair[0], pair[1]), found);
        }
    }
}

fn check_pair(
    file: &FileContext<'_>,
    exits: &[bool],
    (earlier, later): (NodeId, NodeId),
    found: &mut Diagnostics,
) {
    if is_set(file.ast, exits, earlier) && starts_on_next_line(file.ast, earlier, later) {
        report(file, later, found);
    }
}

fn exits(ast: &Ast) -> Vec<bool> {
    let nodes: Vec<NodeId> = ast.nodes().collect();
    let mut exits = vec![false; nodes.len()];
    for (at, node) in nodes.iter().enumerate().rev() {
        exits[at] = matches!(ast.kind(*node), NodeKind::Stmt(Stmt::Return { .. }))
            || ast.blocks(*node).iter().any(|block| {
                let last = block.statements.last();
                last.is_some_and(|last| is_set(ast, &exits, *last))
            });
    }
    exits
}

fn is_set(ast: &Ast, exits: &[bool], node: NodeId) -> bool {
    ast.position(node)
        .is_some_and(|at| exits.get(at) == Some(&true))
}

fn report(file: &FileContext<'_>, statement: NodeId, found: &mut Diagnostics) {
    let start = file.ast.statement_start(statement);
    let rest = file.ast.source().get(start..).unwrap_or_default();
    let line = rest
        .split(['\r', '\n'])
        .next()
        .unwrap_or_default()
        .trim_end();
    let message = format!("blank line needed before `{line}`");
    let range = TextRange {
        start,
        end: file.ast.range(statement).end,
    };
    let subject = file.ast.enclosing_dotted_name(statement);
    found.push_range_within(&file.place, range, subject.as_deref(), message);
}
