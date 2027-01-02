use crate::error::LexError;
use crate::lexer::cursor::{FORM_FEED, byte_at, continuation_end, is_line_end, starts_gap};
use crate::lexer::{Lexer, push};
use crate::token::TokenKind;

const MAX_LEVELS: usize = 99;
const MAX_COLUMN: usize = 2_147_483_647;
const TAB_SIZE: usize = 8;

#[derive(Clone, Copy)]
pub(crate) struct Column {
    tab_to_eight: usize,
    tab_as_one: usize,
}

#[derive(Clone, Copy)]
struct Scan {
    end: usize,
    line: usize,
    column: Column,
    joined: usize,
}

pub(crate) fn zero_column() -> Column {
    Column {
        tab_to_eight: 0,
        tab_as_one: 0,
    }
}

fn advance(column: Column, byte: u8, pos: usize) -> Result<Column, LexError> {
    if column.tab_to_eight > MAX_COLUMN || column.tab_as_one > MAX_COLUMN {
        return Err(LexError::IndentTooWide { offset: pos });
    }
    if byte == FORM_FEED {
        return Ok(zero_column());
    }
    let tab_to_eight = if byte == b'\t' {
        column.tab_to_eight + TAB_SIZE - column.tab_to_eight % TAB_SIZE
    } else {
        column.tab_to_eight + 1
    };
    Ok(Column {
        tab_to_eight,
        tab_as_one: column.tab_as_one + 1,
    })
}

fn scan_step(source: &[u8], scan: Scan) -> Result<Scan, LexError> {
    let pos = scan.end;
    if source[pos] == b'\\' {
        let end = continuation_end(source, pos)?;
        let joined = if scan.joined == 0 {
            scan.column.tab_to_eight
        } else {
            scan.joined
        };
        return Ok(Scan {
            end,
            line: end,
            column: scan.column,
            joined,
        });
    }
    let column = advance(scan.column, source[pos], pos)?;
    Ok(Scan {
        end: pos + 1,
        line: scan.line,
        column,
        joined: scan.joined,
    })
}

#[expect(
    clippy::needless_bitwise_bool,
    reason = "compare all four in-bounds bytes together without a branch per space"
)]
fn four_spaces(source: &[u8], pos: usize) -> bool {
    (source[pos] == b' ')
        & (source[pos + 1] == b' ')
        & (source[pos + 2] == b' ')
        & (source[pos + 3] == b' ')
}

fn space_prefix(source: &[u8], start: usize) -> usize {
    let mut pos = start;
    while pos < source.len()
        && source.len() - pos >= 4
        && pos - start <= MAX_COLUMN - 4
        && four_spaces(source, pos)
    {
        pos += 4;
    }
    pos
}

fn scan_indentation(source: &[u8], start: usize) -> Result<Scan, LexError> {
    let end = space_prefix(source, start);
    let width = end - start;
    let mut scan = Scan {
        end,
        line: start,
        column: Column {
            tab_to_eight: width,
            tab_as_one: width,
        },
        joined: 0,
    };
    while scan.end < source.len() && starts_gap(source[scan.end]) {
        scan = scan_step(source, scan)?;
    }
    Ok(scan)
}

fn final_column(scan: Scan) -> Column {
    if scan.joined == 0 {
        scan.column
    } else {
        Column {
            tab_to_eight: scan.joined,
            tab_as_one: scan.joined,
        }
    }
}

pub(crate) fn lex_line_start<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    let scan = scan_indentation(source, state.pos)?;
    let next = byte_at(source, scan.end);
    if scan.end >= source.len() || is_line_end(next) || next == b'#' {
        state.pos = scan.end;
        return Ok(());
    }
    let column = final_column(scan);
    if column.tab_to_eight > state.indent.tab_to_eight {
        return lex_indent(state, column, scan.line, scan.end);
    }
    state.pos = scan.end;
    lex_dedents(state, column, scan.end)
}

fn lex_indent<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    column: Column,
    start: usize,
    end: usize,
) -> Result<(), LexError> {
    if state.levels >= MAX_LEVELS {
        return Err(LexError::TooManyIndentLevels { offset: end });
    }
    if column.tab_as_one <= state.indent.tab_as_one {
        return Err(LexError::InconsistentTabs { offset: end });
    }
    save_indent(state);
    state.indent = column;
    state.pos = end;
    push(state, TokenKind::Indent, start, end);
    Ok(())
}

pub(crate) fn lex_dedents<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    column: Column,
    at: usize,
) -> Result<(), LexError> {
    while state.indent.tab_to_eight > column.tab_to_eight {
        restore_indent(state);
        push(state, TokenKind::Dedent, at, at);
    }
    if state.indent.tab_to_eight != column.tab_to_eight {
        return Err(LexError::InconsistentDedent { offset: at });
    }
    if state.indent.tab_as_one != column.tab_as_one {
        return Err(LexError::InconsistentTabs { offset: at });
    }
    Ok(())
}

fn save_indent<const COMPACT: bool>(state: &mut Lexer<COMPACT>) {
    if state.levels < state.outer_indents.len() {
        state.outer_indents[state.levels] = state.indent;
    } else {
        state.outer_indents.push(state.indent);
    }
    state.levels += 1;
}

fn restore_indent<const COMPACT: bool>(state: &mut Lexer<COMPACT>) {
    if state.levels == 0 {
        state.indent = zero_column();
        return;
    }
    state.levels -= 1;
    state.indent = state.outer_indents[state.levels];
}

#[cfg(test)]
mod tests {
    use super::{scan_indentation, space_prefix};

    #[test]
    fn space_blocks_stop_at_the_first_other_byte_or_short_tail() {
        for n in 0..=17 {
            let source = [b' '; 18];
            assert_eq!(space_prefix(&source[..=n], 1), 1 + n / 4 * 4);
            let mut mixed = [b' '; 22];
            mixed[n + 1] = b'\t';
            assert_eq!(space_prefix(&mixed, 1), 1 + n / 4 * 4);
        }
    }

    #[test]
    fn space_blocks_preserve_columns_and_continuations() {
        for (src, end, line, wide, narrow, joined) in [
            (&b"        \t x"[..], 10, 0, 17, 10, 0),
            (b"     \x0c  x", 8, 0, 2, 2, 0),
            (b"    \\\r\n  x", 9, 7, 6, 6, 4),
        ] {
            let Ok(scan) = scan_indentation(src, 0) else {
                panic!("unexpected indentation error");
            };
            assert_eq!((scan.end, scan.line, scan.joined), (end, line, joined));
            assert_eq!(
                (scan.column.tab_to_eight, scan.column.tab_as_one),
                (wide, narrow)
            );
        }
    }
}
