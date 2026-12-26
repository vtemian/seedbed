use seedbed_python::NodeId;
use seedbed_python_ast::Ast;

pub(super) fn next_statement(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    let owner = ast.enclosing_statement(ast.parent(statement)?)?;
    let start = ast.range(statement).start;
    ast.blocks(owner).into_iter().find_map(|block| {
        let statements = block.statements;
        let at = statements.partition_point(|other| ast.range(*other).start < start);
        let found = statements.get(at)?;
        (found.0 == statement.0)
            .then(|| statements.get(at + 1).copied())
            .flatten()
    })
}
