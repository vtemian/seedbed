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

fn scan_indentation(source: &[u8], start: usize) -> Result<Scan, LexError> {
    let mut scan = Scan {
        end: start,
        line: start,
        column: zero_column(),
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

pub(crate) fn lex_line_start(source: &[u8], mut state: Lexer) -> Result<Lexer, LexError> {
    let scan = scan_indentation(source, state.pos)?;
    let next = byte_at(source, scan.end);
    if scan.end >= source.len() || is_line_end(next) || next == b'#' {
        state.pos = scan.end;
        return Ok(state);
    }
    let column = final_column(scan);
    if column.tab_to_eight > state.indent.tab_to_eight {
        return lex_indent(state, column, scan.line, scan.end);
    }
    state.pos = scan.end;
    lex_dedents(state, column, scan.end)
}

fn lex_indent(state: Lexer, column: Column, start: usize, end: usize) -> Result<Lexer, LexError> {
    if state.levels >= MAX_LEVELS {
        return Err(LexError::TooManyIndentLevels { offset: end });
    }
    if column.tab_as_one <= state.indent.tab_as_one {
        return Err(LexError::InconsistentTabs { offset: end });
    }
    let mut state = save_indent(state);
    state.indent = column;
    state.pos = end;
    Ok(push(state, TokenKind::Indent, start, end))
}

pub(crate) fn lex_dedents(mut state: Lexer, column: Column, at: usize) -> Result<Lexer, LexError> {
    while state.indent.tab_to_eight > column.tab_to_eight {
        state = restore_indent(state);
        state = push(state, TokenKind::Dedent, at, at);
    }
    if state.indent.tab_to_eight != column.tab_to_eight {
        return Err(LexError::InconsistentDedent { offset: at });
    }
    if state.indent.tab_as_one != column.tab_as_one {
        return Err(LexError::InconsistentTabs { offset: at });
    }
    Ok(state)
}

fn save_indent(mut state: Lexer) -> Lexer {
    if state.levels < state.outer_indents.len() {
        state.outer_indents[state.levels] = state.indent;
    } else {
        state.outer_indents.push(state.indent);
    }
    state.levels += 1;
    state
}

fn restore_indent(mut state: Lexer) -> Lexer {
    if state.levels == 0 {
        state.indent = zero_column();
        return state;
    }
    state.levels -= 1;
    state.indent = state.outer_indents[state.levels];
    state
}
