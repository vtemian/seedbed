use seedbed_python::{TextRange, TokenKind};
use seedbed_python_ast::Ast;

use crate::diagnostic::Diagnostics;
use crate::ruff::comment_spans;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const EMPTY_COMMENT: Rule = Rule {
    name: "empty-comment",
    summary: "a comment with no text",
    advice: "delete the empty comment",
    origin: Origin::Ruff("PLR2044"),
    exempt_roles: &[],
    check: Check::File(check_empty_comment),
};

struct Block {
    empty: Vec<TextRange>,
    size: usize,
    has_text: bool,
    column: usize,
    next_line: usize,
}

fn check_empty_comment(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let mut block: Option<Block> = None;
    let comments = ast.tokens().iter();
    for comment in comments.filter(|token| token.kind == TokenKind::Comment) {
        let range = comment.range;
        let is_empty = ast
            .text(range)
            .chars()
            .skip(1)
            .all(|character| matches!(character, ' ' | '\t' | '\x0c'));
        let start = comment_spans::line_start(ast, range.start);
        let report = TextRange {
            start: range.start,
            end: comment_spans::line_end(ast, range.start),
        };
        let before = ast.text(TextRange {
            start,
            end: range.start,
        });
        let is_own_line = before
            .trim_start_matches('\u{feff}')
            .chars()
            .all(|character| matches!(character, ' ' | '\t' | '\x0c'));
        if !is_own_line {
            close(file, block.take(), found);
            if is_empty {
                push(file, report, found);
            }
            continue;
        }
        let column = range.start - start;
        let next_line = following_line(ast, report.end);
        let continues = block
            .as_ref()
            .is_some_and(|block| block.next_line == start && block.column == column);
        if !continues {
            close(file, block.take(), found);
        }
        let block = block.get_or_insert_with(|| Block {
            empty: Vec::new(),
            size: 0,
            has_text: false,
            column,
            next_line,
        });
        block.size += 1;
        block.has_text |= !is_empty;
        block.next_line = next_line;
        if is_empty {
            block.empty.push(report);
        }
    }
    close(file, block, found);
}

fn following_line(ast: &Ast, end: usize) -> usize {
    let rest = ast.source().get(end..).unwrap_or_default();
    end + if rest.starts_with("\r\n") { 2 } else { 1 }
}

fn close(file: &FileContext<'_>, block: Option<Block>, found: &mut Diagnostics) {
    let Some(block) = block else {
        return;
    };
    if block.size > 1 && block.has_text {
        return;
    }
    for range in block.empty {
        push(file, range, found);
    }
}

fn push(file: &FileContext<'_>, range: TextRange, found: &mut Diagnostics) {
    found.push_range(&file.place, range, "line with an empty comment".to_owned());
}
