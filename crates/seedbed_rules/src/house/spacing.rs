use seedbed_python::NodeId;
use seedbed_python_ast::Ast;

pub(crate) fn starts_on_next_line(ast: &Ast, earlier: NodeId, later: NodeId) -> bool {
    let between = ast.range(earlier).end..ast.statement_start(later);
    let gap = ast.source().as_bytes().get(between).unwrap_or_default();
    line_ends(gap).count() == 1
}

pub(crate) fn line_ends(text: &[u8]) -> impl Iterator<Item = usize> + '_ {
    text.iter().enumerate().filter_map(|(at, byte)| {
        let ends = *byte == b'\n' || (*byte == b'\r' && text.get(at + 1) != Some(&b'\n'));
        ends.then_some(at)
    })
}
