mod cursor;

use alloc::vec::Vec;

use crate::error::LexError;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use cursor::{
    byte_at, is_digit, is_line_end, is_name_start, scan_comment, scan_digits, scan_name,
    scan_spaces,
};

struct Lexer {
    pos: usize,
    depth: usize,
    at_line_start: bool,
    line_has_token: bool,
    indent: usize,
    outer_indents: Vec<usize>,
    levels: usize,
    tokens: Vec<Token>,
}

pub fn tokenize(source: &[u8]) -> Result<Vec<Token>, LexError> {
    let mut state = Lexer {
        pos: 0,
        depth: 0,
        at_line_start: true,
        line_has_token: false,
        indent: 0,
        outer_indents: Vec::new(),
        levels: 0,
        tokens: Vec::new(),
    };
    while state.pos < source.len() {
        state = lex_step(source, state)?;
    }
    finish(source, state)
}

fn push(mut state: Lexer, kind: TokenKind, start: usize, end: usize) -> Lexer {
    state.tokens.push(Token {
        kind,
        range: TextRange { start, end },
    });
    state
}

fn emit(state: Lexer, kind: TokenKind, end: usize) -> Lexer {
    let start = state.pos;
    let mut state = push(state, kind, start, end);
    state.pos = end;
    state.line_has_token = true;
    state
}

fn lex_step(source: &[u8], state: Lexer) -> Result<Lexer, LexError> {
    let mut state = if state.at_line_start && state.depth == 0 {
        lex_line_start(source, state)?
    } else {
        state
    };
    state.at_line_start = false;
    state.pos = scan_spaces(source, state.pos);
    if state.pos < source.len() {
        lex_token(source, state)
    } else {
        Ok(state)
    }
}

fn lex_line_start(source: &[u8], mut state: Lexer) -> Result<Lexer, LexError> {
    let start = state.pos;
    let end = scan_spaces(source, start);
    let next = byte_at(source, end);
    if end >= source.len() || is_line_end(next) || next == b'#' {
        return Ok(state);
    }
    if next == b'\t' {
        return Err(LexError::TabInIndentation { offset: end });
    }
    let width = end - start;
    state.pos = end;
    if width > state.indent {
        let mut state = save_indent(state);
        state.indent = width;
        return Ok(push(state, TokenKind::Indent, start, end));
    }
    lex_dedents(state, width, end)
}

fn lex_dedents(mut state: Lexer, width: usize, at: usize) -> Result<Lexer, LexError> {
    while state.indent > width {
        state = restore_indent(state);
        state = push(state, TokenKind::Dedent, at, at);
    }
    if state.indent == width {
        Ok(state)
    } else {
        Err(LexError::InconsistentDedent { offset: at })
    }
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
        state.indent = 0;
        return state;
    }
    state.levels -= 1;
    state.indent = state.outer_indents[state.levels];
    state
}

fn lex_token(source: &[u8], state: Lexer) -> Result<Lexer, LexError> {
    let start = state.pos;
    let byte = source[start];
    if is_name_start(byte) {
        return Ok(emit(state, TokenKind::Name, scan_name(source, start + 1)));
    }
    if is_digit(byte) {
        return Ok(emit(
            state,
            TokenKind::Number,
            scan_digits(source, start + 1),
        ));
    }
    if byte == b'#' {
        return Ok(lex_comment(source, state));
    }
    if is_line_end(byte) {
        return Ok(lex_newline(source, state));
    }
    lex_operator(source, state)
}

fn lex_comment(source: &[u8], state: Lexer) -> Lexer {
    let start = state.pos;
    let end = scan_comment(source, start + 1);
    let mut state = push(state, TokenKind::Comment, start, end);
    state.pos = end;
    state
}

fn lex_newline(source: &[u8], state: Lexer) -> Lexer {
    let start = state.pos;
    let end = if source[start] == b'\r' && byte_at(source, start + 1) == b'\n' {
        start + 2
    } else {
        start + 1
    };
    let kind = if state.depth == 0 && state.line_has_token {
        TokenKind::Newline
    } else {
        TokenKind::NonLogicalNewline
    };
    let mut state = push(state, kind, start, end);
    state.pos = end;
    state.at_line_start = true;
    state.line_has_token = false;
    state
}

fn lex_operator(source: &[u8], state: Lexer) -> Result<Lexer, LexError> {
    let start = state.pos;
    match source[start] {
        b'(' => Ok(open(state, TokenKind::Lpar)),
        b'[' => Ok(open(state, TokenKind::Lsqb)),
        b'{' => Ok(open(state, TokenKind::Lbrace)),
        b')' => close(state, TokenKind::Rpar),
        b']' => close(state, TokenKind::Rsqb),
        b'}' => close(state, TokenKind::Rbrace),
        b':' => Ok(emit(state, TokenKind::Colon, start + 1)),
        b',' => Ok(emit(state, TokenKind::Comma, start + 1)),
        b'.' => Ok(emit(state, TokenKind::Dot, start + 1)),
        b'+' => Ok(emit(state, TokenKind::Plus, start + 1)),
        b'-' => Ok(emit(state, TokenKind::Minus, start + 1)),
        b'*' => Ok(emit(state, TokenKind::Star, start + 1)),
        b'/' => Ok(emit(state, TokenKind::Slash, start + 1)),
        b'=' if byte_at(source, start + 1) == b'=' => {
            Ok(emit(state, TokenKind::EqEqual, start + 2))
        }
        b'=' => Ok(emit(state, TokenKind::Equal, start + 1)),
        _ => Err(LexError::UnexpectedByte { offset: start }),
    }
}

fn open(mut state: Lexer, kind: TokenKind) -> Lexer {
    state.depth += 1;
    let end = state.pos + 1;
    emit(state, kind, end)
}

fn close(mut state: Lexer, kind: TokenKind) -> Result<Lexer, LexError> {
    if state.depth == 0 {
        return Err(LexError::UnmatchedBracket { offset: state.pos });
    }
    state.depth -= 1;
    let end = state.pos + 1;
    Ok(emit(state, kind, end))
}

fn finish(source: &[u8], state: Lexer) -> Result<Vec<Token>, LexError> {
    let end = source.len();
    if state.depth > 0 {
        return Err(LexError::UnclosedBracket { offset: end });
    }
    let state = if state.line_has_token {
        push(state, TokenKind::Newline, end, end)
    } else {
        state
    };
    let state = lex_dedents(state, 0, end)?;
    Ok(push(state, TokenKind::EndOfFile, end, end).tokens)
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::tokenize;
    use crate::error::LexError;

    fn lex(source: &str) -> String {
        match tokenize(source.as_bytes()) {
            Ok(tokens) => {
                let mut lines = Vec::new();
                for token in &tokens {
                    lines.push(format!(
                        "{} {}..{}\n",
                        token.kind.name(),
                        token.range.start,
                        token.range.end
                    ));
                }
                lines.concat()
            }
            Err(error) => failure(error),
        }
    }

    fn failure(error: LexError) -> String {
        match error {
            LexError::UnexpectedByte { offset } => format!("UnexpectedByte {offset}\n"),
            LexError::TabInIndentation { offset } => format!("TabInIndentation {offset}\n"),
            LexError::InconsistentDedent { offset } => format!("InconsistentDedent {offset}\n"),
            LexError::UnmatchedBracket { offset } => format!("UnmatchedBracket {offset}\n"),
            LexError::UnclosedBracket { offset } => format!("UnclosedBracket {offset}\n"),
        }
    }

    #[test]
    fn empty_source_is_only_end_of_file() {
        assert_eq!(lex(""), "EndOfFile 0..0\n");
    }

    #[test]
    fn names_numbers_and_operators() {
        assert_eq!(
            lex("x1 = 42 == y\n"),
            "Name 0..2\nEqual 3..4\nNumber 5..7\nEqEqual 8..10\nName 11..12\nNewline 12..13\nEndOfFile 13..13\n"
        );
    }

    #[test]
    fn missing_final_newline_still_ends_the_line() {
        assert_eq!(lex("x"), "Name 0..1\nNewline 1..1\nEndOfFile 1..1\n");
    }

    #[test]
    fn blank_and_comment_lines_are_not_logical_lines() {
        assert_eq!(
            lex("\n# c\nx # d\n"),
            "NonLogicalNewline 0..1\nComment 1..4\nNonLogicalNewline 4..5\nName 5..6\nComment 7..10\nNewline 10..11\nEndOfFile 11..11\n"
        );
    }

    #[test]
    fn carriage_return_line_feed_is_one_newline() {
        assert_eq!(
            lex("x\r\ny\r"),
            "Name 0..1\nNewline 1..3\nName 3..4\nNewline 4..5\nEndOfFile 5..5\n"
        );
    }

    #[test]
    fn newlines_inside_brackets_are_not_logical() {
        assert_eq!(
            lex("f(a,\n  b)\n"),
            "Name 0..1\nLpar 1..2\nName 2..3\nComma 3..4\nNonLogicalNewline 4..5\nName 7..8\nRpar 8..9\nNewline 9..10\nEndOfFile 10..10\n"
        );
    }

    #[test]
    fn indentation_opens_and_closes_blocks() {
        assert_eq!(
            lex("a:\n  b:\n    c\n  d\ne\n"),
            "Name 0..1\nColon 1..2\nNewline 2..3\nIndent 3..5\nName 5..6\nColon 6..7\nNewline 7..8\nIndent 8..12\nName 12..13\nNewline 13..14\nDedent 16..16\nName 16..17\nNewline 17..18\nDedent 18..18\nName 18..19\nNewline 19..20\nEndOfFile 20..20\n"
        );
    }

    #[test]
    fn open_blocks_are_closed_at_the_end() {
        assert_eq!(
            lex("a:\n  b:\n    c"),
            "Name 0..1\nColon 1..2\nNewline 2..3\nIndent 3..5\nName 5..6\nColon 6..7\nNewline 7..8\nIndent 8..12\nName 12..13\nNewline 13..13\nDedent 13..13\nDedent 13..13\nEndOfFile 13..13\n"
        );
    }

    #[test]
    fn blank_and_comment_lines_do_not_change_indentation() {
        assert_eq!(
            lex("a:\n  b\n\n# c\n  d\n"),
            "Name 0..1\nColon 1..2\nNewline 2..3\nIndent 3..5\nName 5..6\nNewline 6..7\nNonLogicalNewline 7..8\nComment 8..11\nNonLogicalNewline 11..12\nName 14..15\nNewline 15..16\nDedent 16..16\nEndOfFile 16..16\n"
        );
    }

    #[test]
    fn errors_carry_the_offset() {
        assert_eq!(lex("x = $"), "UnexpectedByte 4\n");
        assert_eq!(lex("a:\n\tb\n"), "TabInIndentation 3\n");
        assert_eq!(lex("a:\n    b\n  c\n"), "InconsistentDedent 11\n");
        assert_eq!(lex("x)"), "UnmatchedBracket 1\n");
        assert_eq!(lex("f(x"), "UnclosedBracket 3\n");
    }
}
