use seedbed_python_ast::Ast;

use crate::ruff::char_width;
use crate::ruff::comment_spans;

const LINE_LENGTH: usize = 120;
const TAB: usize = 4;

pub(super) fn of(text: &str) -> usize {
    text.chars().map(of_char).sum()
}

pub(super) fn of_char(character: char) -> usize {
    if character.is_control() {
        return 0;
    }
    char_width::of(character)
}

pub(super) fn fits_after_indent(ast: &Ast, start: usize, content: usize) -> bool {
    let line = comment_spans::line_start(ast, start);
    let prefix = ast.source().get(line..start).unwrap_or_default();
    let width = prefix.chars().fold(0, |width, character| {
        if character == '\t' {
            width + TAB - width % TAB
        } else {
            width + of_char(character)
        }
    });
    width + content <= LINE_LENGTH
}
