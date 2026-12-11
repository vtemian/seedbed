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
    tokens: Vec<Token>,
}

pub fn tokenize(source: &[u8]) -> Result<Vec<Token>, LexError> {
    let mut lexer = Lexer {
        pos: 0,
        depth: 0,
        at_line_start: true,
        line_has_token: false,
        indent: 0,
        outer_indents: Vec::new(),
        tokens: Vec::new(),
    };
    while lexer.pos < source.len() {
        lexer = lex_step(source, lexer)?;
    }
    finish(source, lexer)
}

fn push(mut lexer: Lexer, kind: TokenKind, start: usize, end: usize) -> Lexer {
    lexer.tokens.push(Token {
        kind,
        range: TextRange { start, end },
    });
    lexer
}

fn emit(lexer: Lexer, kind: TokenKind, end: usize) -> Lexer {
    let start = lexer.pos;
    let mut lexer = push(lexer, kind, start, end);
    lexer.pos = end;
    lexer.line_has_token = true;
    lexer
}

fn lex_step(source: &[u8], lexer: Lexer) -> Result<Lexer, LexError> {
    let mut lexer = if lexer.at_line_start && lexer.depth == 0 {
        lex_line_start(source, lexer)?
    } else {
        lexer
    };
    lexer.at_line_start = false;
    lexer.pos = scan_spaces(source, lexer.pos);
    if lexer.pos < source.len() {
        lex_token(source, lexer)
    } else {
        Ok(lexer)
    }
}

fn lex_line_start(source: &[u8], mut lexer: Lexer) -> Result<Lexer, LexError> {
    let start = lexer.pos;
    let end = scan_spaces(source, start);
    let next = byte_at(source, end);
    if end >= source.len() || is_line_end(next) || next == b'#' {
        return Ok(lexer);
    }
    if next == b'\t' {
        return Err(LexError::TabInIndentation { offset: end });
    }
    let width = end - start;
    lexer.pos = end;
    if width > lexer.indent {
        lexer.outer_indents.push(lexer.indent);
        lexer.indent = width;
        return Ok(push(lexer, TokenKind::Indent, start, end));
    }
    lex_dedents(lexer, width, end)
}

fn lex_dedents(mut lexer: Lexer, width: usize, at: usize) -> Result<Lexer, LexError> {
    while lexer.indent > width {
        lexer.indent = lexer.outer_indents.pop().unwrap_or(0);
        lexer = push(lexer, TokenKind::Dedent, at, at);
    }
    if lexer.indent == width {
        Ok(lexer)
    } else {
        Err(LexError::InconsistentDedent { offset: at })
    }
}

fn lex_token(source: &[u8], lexer: Lexer) -> Result<Lexer, LexError> {
    let start = lexer.pos;
    let byte = source[start];
    if is_name_start(byte) {
        return Ok(emit(lexer, TokenKind::Name, scan_name(source, start + 1)));
    }
    if is_digit(byte) {
        return Ok(emit(
            lexer,
            TokenKind::Number,
            scan_digits(source, start + 1),
        ));
    }
    if byte == b'#' {
        return Ok(lex_comment(source, lexer));
    }
    if is_line_end(byte) {
        return Ok(lex_newline(source, lexer));
    }
    lex_operator(source, lexer)
}

fn lex_comment(source: &[u8], lexer: Lexer) -> Lexer {
    let start = lexer.pos;
    let end = scan_comment(source, start + 1);
    let mut lexer = push(lexer, TokenKind::Comment, start, end);
    lexer.pos = end;
    lexer
}

fn lex_newline(source: &[u8], lexer: Lexer) -> Lexer {
    let start = lexer.pos;
    let end = if source[start] == b'\r' && byte_at(source, start + 1) == b'\n' {
        start + 2
    } else {
        start + 1
    };
    let kind = if lexer.depth == 0 && lexer.line_has_token {
        TokenKind::Newline
    } else {
        TokenKind::NonLogicalNewline
    };
    let mut lexer = push(lexer, kind, start, end);
    lexer.pos = end;
    lexer.at_line_start = true;
    lexer.line_has_token = false;
    lexer
}

fn lex_operator(source: &[u8], lexer: Lexer) -> Result<Lexer, LexError> {
    let start = lexer.pos;
    match source[start] {
        b'(' => Ok(open(lexer, TokenKind::Lpar)),
        b'[' => Ok(open(lexer, TokenKind::Lsqb)),
        b'{' => Ok(open(lexer, TokenKind::Lbrace)),
        b')' => close(lexer, TokenKind::Rpar),
        b']' => close(lexer, TokenKind::Rsqb),
        b'}' => close(lexer, TokenKind::Rbrace),
        b':' => Ok(emit(lexer, TokenKind::Colon, start + 1)),
        b',' => Ok(emit(lexer, TokenKind::Comma, start + 1)),
        b'.' => Ok(emit(lexer, TokenKind::Dot, start + 1)),
        b'+' => Ok(emit(lexer, TokenKind::Plus, start + 1)),
        b'-' => Ok(emit(lexer, TokenKind::Minus, start + 1)),
        b'*' => Ok(emit(lexer, TokenKind::Star, start + 1)),
        b'/' => Ok(emit(lexer, TokenKind::Slash, start + 1)),
        b'=' if byte_at(source, start + 1) == b'=' => {
            Ok(emit(lexer, TokenKind::EqEqual, start + 2))
        }
        b'=' => Ok(emit(lexer, TokenKind::Equal, start + 1)),
        _ => Err(LexError::UnexpectedByte { offset: start }),
    }
}

fn open(mut lexer: Lexer, kind: TokenKind) -> Lexer {
    lexer.depth += 1;
    let end = lexer.pos + 1;
    emit(lexer, kind, end)
}

fn close(mut lexer: Lexer, kind: TokenKind) -> Result<Lexer, LexError> {
    if lexer.depth == 0 {
        return Err(LexError::UnmatchedBracket { offset: lexer.pos });
    }
    lexer.depth -= 1;
    let end = lexer.pos + 1;
    Ok(emit(lexer, kind, end))
}

fn finish(source: &[u8], lexer: Lexer) -> Result<Vec<Token>, LexError> {
    let end = source.len();
    if lexer.depth > 0 {
        return Err(LexError::UnclosedBracket { offset: end });
    }
    let lexer = if lexer.line_has_token {
        push(lexer, TokenKind::Newline, end, end)
    } else {
        lexer
    };
    let lexer = lex_dedents(lexer, 0, end)?;
    Ok(push(lexer, TokenKind::EndOfFile, end, end).tokens)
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
