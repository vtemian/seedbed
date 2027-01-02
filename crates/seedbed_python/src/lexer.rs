mod cursor;
mod encoding;
mod indentation;
mod interpolated_string;
mod keywords;
mod name;
mod number;
mod string;
mod xid;

use alloc::vec::Vec;

use crate::error::LexError;
use crate::packed::PackedTokens;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use cursor::{byte_at, is_line_end, line_end_width, scan_blanks, scan_comment};
use encoding::{BYTE_ORDER_MARK_WIDTH, check_declaration, check_text, has_byte_order_mark};
use indentation::{Column, lex_dedents, lex_line_start, zero_column};
use interpolated_string::{
    Context, lex_closing_brace, lex_closing_bracket, lex_colon, lex_exclamation, lex_string_start,
    lex_text, strings_closed, text_context,
};
use keywords::keyword;
pub(crate) use name::{constant_letter, constant_name, conversion_letter, future_letter};
use name::{lex_name, scan_name, starts_name};
pub(crate) use number::only_zeros;
use number::{lex_number, starts_number};
use string::{interpolation, is_quote, lex_string, prefix_letter, scan_prefix};

const MAX_BRACKETS: usize = 200;

struct Lexer<const COMPACT: bool> {
    pos: usize,
    depth: usize,
    at_line_start: bool,
    line_has_token: bool,
    indent: Column,
    outer_indents: Vec<Column>,
    levels: usize,
    brackets: Vec<u8>,
    contexts: Vec<Context>,
    context_levels: usize,
    tokens: PackedTokens,
}

#[inline]
pub fn tokenize(source: &[u8]) -> Result<Vec<Token>, LexError> {
    check_text(source)?;
    let tokens = scan::<false>(source)?;
    Ok(tokens.into_tokens())
}

#[inline]
pub fn tokenize_packed(source: &[u8]) -> Result<PackedTokens, LexError> {
    check_text(source)?;
    scan::<true>(source)
}

#[inline(never)]
fn scan<const COMPACT: bool>(source: &[u8]) -> Result<PackedTokens, LexError> {
    let mut state = start_state::<COMPACT>(source)?;
    while state.pos < source.len() {
        lex_step(source, &mut state)?;
    }
    finish(source, state)
}

fn token_capacity(len: usize) -> usize {
    let estimate = len / 4;
    if estimate > 65_536 { 65_536 } else { estimate }
}

fn empty_state<const COMPACT: bool>(len: usize) -> Lexer<COMPACT> {
    Lexer {
        pos: 0,
        depth: 0,
        at_line_start: true,
        line_has_token: false,
        indent: zero_column(),
        outer_indents: Vec::new(),
        levels: 0,
        brackets: Vec::new(),
        contexts: Vec::new(),
        context_levels: 0,
        tokens: PackedTokens::empty(token_capacity(len), COMPACT),
    }
}

fn start_state<const COMPACT: bool>(source: &[u8]) -> Result<Lexer<COMPACT>, LexError> {
    let mut state = empty_state::<COMPACT>(source.len());
    if !has_byte_order_mark(source) {
        check_declaration(source, 0, false)?;
        return Ok(state);
    }
    check_declaration(source, BYTE_ORDER_MARK_WIDTH, true)?;
    push(
        &mut state,
        TokenKind::ByteOrderMark,
        0,
        BYTE_ORDER_MARK_WIDTH,
    );
    state.pos = BYTE_ORDER_MARK_WIDTH;
    Ok(state)
}

#[inline]
fn push<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    kind: TokenKind,
    start: usize,
    end: usize,
) {
    state.tokens.push(
        Token {
            kind,
            range: TextRange { start, end },
        },
        COMPACT,
    );
}

#[inline]
fn emit<const COMPACT: bool>(state: &mut Lexer<COMPACT>, kind: TokenKind, end: usize) {
    let start = state.pos;
    push(state, kind, start, end);
    state.pos = end;
    state.line_has_token = true;
}

#[inline]
fn lex_step<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    match text_context(state) {
        Some(context) => lex_text(source, state, context),
        None => lex_code(source, state),
    }
}

#[inline]
fn lex_code<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    if state.at_line_start && state.depth == 0 {
        lex_line_start(source, state)?;
    }
    state.at_line_start = false;
    state.pos = scan_blanks(source, state.pos)?;
    if state.pos < source.len() {
        lex_token(source, state)
    } else {
        Ok(())
    }
}

#[inline]
fn lex_token<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    let start = state.pos;
    let byte = source[start];
    match byte {
        b'0'..=b'9' | b'.' => {
            if byte == b'.' && !starts_number(source, start) {
                return lex_operator(source, state);
            }
            let end = lex_number(source, start)?;
            emit(state, TokenKind::Number, end);
        }
        b',' => emit(state, TokenKind::Comma, start + 1),
        b'(' => return open(state, TokenKind::Lpar, b')'),
        b'[' => return open(state, TokenKind::Lsqb, b']'),
        b')' => return lex_closing_bracket(state, TokenKind::Rpar, b')'),
        b']' => return lex_closing_bracket(state, TokenKind::Rsqb, b']'),
        b':' => lex_colon(source, state),
        b'=' => {
            let (kind, width) = with_equal(
                byte_at(source, start + 1),
                TokenKind::Equal,
                TokenKind::EqEqual,
                1,
            );
            emit(state, kind, start + width);
        }
        b'#' => lex_comment(source, state),
        b'\n' | b'\r' => lex_newline(source, state),
        b'"' | b'\'' => return lex_quoted(source, state, start, 0),
        b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
            if prefix_letter(byte) != 0 {
                let (quote_at, prefix) = scan_prefix(source, start);
                if is_quote(byte_at(source, quote_at)) {
                    return lex_quoted(source, state, quote_at, prefix);
                }
            }
            let end = scan_name(source, start + 1);
            emit(state, keyword(source, start, end), end);
        }
        _ if starts_name(byte) => {
            let end = lex_name(source, start)?;
            emit(state, keyword(source, start, end), end);
        }
        _ => return lex_operator(source, state),
    }
    Ok(())
}

fn lex_quoted<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
    quote_at: usize,
    prefix: u8,
) -> Result<(), LexError> {
    let Some((kind, raw)) = interpolation(prefix) else {
        let end = lex_string(source, state.pos, quote_at, prefix)?;
        emit(state, TokenKind::String, end);
        return Ok(());
    };
    lex_string_start(source, state, quote_at, kind, raw)
}

fn lex_comment<const COMPACT: bool>(source: &[u8], state: &mut Lexer<COMPACT>) {
    let start = state.pos;
    let end = scan_comment(source, start + 1);
    push(state, TokenKind::Comment, start, end);
    state.pos = end;
}

#[inline]
fn lex_newline<const COMPACT: bool>(source: &[u8], state: &mut Lexer<COMPACT>) {
    let start = state.pos;
    let end = start + line_end_width(source, start);
    let kind = if state.depth == 0 && state.line_has_token {
        TokenKind::Newline
    } else {
        TokenKind::NonLogicalNewline
    };
    push(state, kind, start, end);
    state.pos = end;
    state.at_line_start = true;
    state.line_has_token = false;
}

#[expect(
    clippy::inline_always,
    reason = "keep operator dispatch and token emission in the same scan loop"
)]
#[inline(always)]
fn lex_operator<const COMPACT: bool>(
    source: &[u8],
    state: &mut Lexer<COMPACT>,
) -> Result<(), LexError> {
    let start = state.pos;
    match source[start] {
        b'(' => open(state, TokenKind::Lpar, b')'),
        b'[' => open(state, TokenKind::Lsqb, b']'),
        b'{' => open(state, TokenKind::Lbrace, b'}'),
        b')' => lex_closing_bracket(state, TokenKind::Rpar, b')'),
        b']' => lex_closing_bracket(state, TokenKind::Rsqb, b']'),
        b'}' => lex_closing_brace(state),
        b':' => {
            lex_colon(source, state);
            Ok(())
        }
        b'!' => lex_exclamation(source, state),
        first => {
            let second = byte_at(source, start + 1);
            let third = byte_at(source, start + 2);
            match operator(first, second, third) {
                Some((kind, width)) => {
                    emit(state, kind, start + width);
                    Ok(())
                }
                None => Err(LexError::UnexpectedByte { offset: start }),
            }
        }
    }
}

fn operator(first: u8, second: u8, third: u8) -> Option<(TokenKind, usize)> {
    match first {
        b',' => Some((TokenKind::Comma, 1)),
        b';' => Some((TokenKind::Semi, 1)),
        b'.' => Some(dot(second, third)),
        b'+' => Some(with_equal(second, TokenKind::Plus, TokenKind::PlusEqual, 1)),
        b'-' => Some(minus(second)),
        b'*' => Some(star(second, third)),
        b'/' => Some(slash(second, third)),
        b'<' => Some(less(second, third)),
        b'>' => Some(greater(second, third)),
        b'=' => Some(with_equal(second, TokenKind::Equal, TokenKind::EqEqual, 1)),
        b'%' => Some(with_equal(
            second,
            TokenKind::Percent,
            TokenKind::PercentEqual,
            1,
        )),
        b'&' => Some(with_equal(
            second,
            TokenKind::Amper,
            TokenKind::AmperEqual,
            1,
        )),
        b'|' => Some(with_equal(second, TokenKind::Vbar, TokenKind::VbarEqual, 1)),
        b'^' => Some(with_equal(
            second,
            TokenKind::Circumflex,
            TokenKind::CircumflexEqual,
            1,
        )),
        b'@' => Some(with_equal(second, TokenKind::At, TokenKind::AtEqual, 1)),
        b'~' => Some((TokenKind::Tilde, 1)),
        _ => None,
    }
}

fn with_equal(next: u8, plain: TokenKind, equal: TokenKind, width: usize) -> (TokenKind, usize) {
    if next == b'=' {
        (equal, width + 1)
    } else {
        (plain, width)
    }
}

fn dot(second: u8, third: u8) -> (TokenKind, usize) {
    if second == b'.' && third == b'.' {
        (TokenKind::Ellipsis, 3)
    } else {
        (TokenKind::Dot, 1)
    }
}

fn minus(second: u8) -> (TokenKind, usize) {
    if second == b'>' {
        (TokenKind::Rarrow, 2)
    } else {
        with_equal(second, TokenKind::Minus, TokenKind::MinEqual, 1)
    }
}

fn star(second: u8, third: u8) -> (TokenKind, usize) {
    if second == b'*' {
        with_equal(third, TokenKind::DoubleStar, TokenKind::DoubleStarEqual, 2)
    } else {
        with_equal(second, TokenKind::Star, TokenKind::StarEqual, 1)
    }
}

fn slash(second: u8, third: u8) -> (TokenKind, usize) {
    if second == b'/' {
        with_equal(
            third,
            TokenKind::DoubleSlash,
            TokenKind::DoubleSlashEqual,
            2,
        )
    } else {
        with_equal(second, TokenKind::Slash, TokenKind::SlashEqual, 1)
    }
}

fn less(second: u8, third: u8) -> (TokenKind, usize) {
    if second == b'<' {
        with_equal(third, TokenKind::LeftShift, TokenKind::LeftShiftEqual, 2)
    } else {
        with_equal(second, TokenKind::Less, TokenKind::LessEqual, 1)
    }
}

fn greater(second: u8, third: u8) -> (TokenKind, usize) {
    if second == b'>' {
        with_equal(third, TokenKind::RightShift, TokenKind::RightShiftEqual, 2)
    } else {
        with_equal(second, TokenKind::Greater, TokenKind::GreaterEqual, 1)
    }
}

#[inline]
fn open<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    kind: TokenKind,
    closing: u8,
) -> Result<(), LexError> {
    if state.depth >= MAX_BRACKETS {
        return Err(LexError::TooManyNestedBrackets { offset: state.pos });
    }
    if state.depth < state.brackets.len() {
        state.brackets[state.depth] = closing;
    } else {
        state.brackets.push(closing);
    }
    state.depth += 1;
    let end = state.pos + 1;
    emit(state, kind, end);
    Ok(())
}

fn closes_last_open<const COMPACT: bool>(state: &Lexer<COMPACT>, closing: u8) -> bool {
    let depth = state.depth;
    if depth == 0 || depth > state.brackets.len() {
        return false;
    }
    state.brackets[depth - 1] == closing
}

#[inline]
fn close<const COMPACT: bool>(
    state: &mut Lexer<COMPACT>,
    kind: TokenKind,
    closing: u8,
) -> Result<(), LexError> {
    if !closes_last_open(state, closing) {
        return Err(LexError::UnmatchedBracket { offset: state.pos });
    }
    state.depth -= 1;
    let end = state.pos + 1;
    emit(state, kind, end);
    Ok(())
}

fn ends_inside_a_line(source: &[u8]) -> bool {
    let len = source.len();
    let text_start = if has_byte_order_mark(source) {
        BYTE_ORDER_MARK_WIDTH
    } else {
        0
    };
    len > text_start && !is_line_end(source[len - 1])
}

fn finish<const COMPACT: bool>(
    source: &[u8],
    mut state: Lexer<COMPACT>,
) -> Result<PackedTokens, LexError> {
    let end = source.len();
    strings_closed(&state)?;
    if state.depth > 0 {
        return Err(LexError::UnclosedBracket { offset: end });
    }
    if state.line_has_token {
        push(&mut state, TokenKind::Newline, end, end);
    } else if ends_inside_a_line(source) {
        push(&mut state, TokenKind::NonLogicalNewline, end, end);
    }
    lex_dedents(&mut state, zero_column(), end)?;
    push(&mut state, TokenKind::EndOfFile, end, end);
    Ok(state.tokens)
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::{tokenize, tokenize_packed};
    use crate::error::LexError;
    use crate::token::Token;

    fn assert_packed(source: &[u8], tokens: &Result<Vec<Token>, LexError>) {
        match (tokens, tokenize_packed(source)) {
            (Ok(full), Ok(packed)) => {
                assert_eq!(packed.len(), full.len());
                for (i, token) in full.iter().enumerate() {
                    let row = packed.get(i).unwrap();
                    assert!(row.kind == token.kind);
                    assert_eq!(row.range.start, token.range.start);
                    assert_eq!(row.range.end, token.range.end);
                }
                assert!(packed.get(full.len()).is_none());
            }
            (Err(a), Err(b)) => assert_eq!(failure(*a), failure(b)),
            (Err(_), Ok(_)) | (Ok(_), Err(_)) => panic!("lexer outputs disagree"),
        }
    }

    fn lex(source: &str) -> String {
        lex_bytes(source.as_bytes())
    }

    fn lex_bytes(source: &[u8]) -> String {
        let tokens = tokenize(source);
        assert_packed(source, &tokens);
        match tokens {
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

    fn kinds(source: &str) -> String {
        let tokens = tokenize(source.as_bytes());
        assert_packed(source.as_bytes(), &tokens);
        match tokens {
            Ok(tokens) => {
                let mut names = Vec::new();
                for token in &tokens {
                    names.push(token.kind.name());
                }
                names.join(" ")
            }
            Err(error) => failure(error),
        }
    }

    fn failure(error: LexError) -> String {
        match error {
            LexError::UnexpectedByte { offset } => format!("UnexpectedByte {offset}\n"),
            LexError::NullByte { offset } => format!("NullByte {offset}\n"),
            LexError::UnsupportedEncoding { offset } => format!("UnsupportedEncoding {offset}\n"),
            LexError::InconsistentTabs { offset } => format!("InconsistentTabs {offset}\n"),
            LexError::TooManyIndentLevels { offset } => format!("TooManyIndentLevels {offset}\n"),
            LexError::IndentTooWide { offset } => format!("IndentTooWide {offset}\n"),
            LexError::TooManyNestedBrackets { offset } => {
                format!("TooManyNestedBrackets {offset}\n")
            }
            LexError::InconsistentDedent { offset } => format!("InconsistentDedent {offset}\n"),
            LexError::UnmatchedBracket { offset } => format!("UnmatchedBracket {offset}\n"),
            LexError::UnclosedBracket { offset } => format!("UnclosedBracket {offset}\n"),
            LexError::TooManyNestedStrings { offset } => {
                format!("TooManyNestedStrings {offset}\n")
            }
            LexError::TooManyNestedFields { offset } => {
                format!("TooManyNestedFields {offset}\n")
            }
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
        assert_eq!(lex("a:\n\tb\n        c\n"), "InconsistentTabs 14\n");
        assert_eq!(lex("a:\n    b\n  c\n"), "InconsistentDedent 11\n");
        assert_eq!(lex("x)"), "UnmatchedBracket 1\n");
        assert_eq!(lex("f(x"), "UnclosedBracket 3\n");
    }

    #[test]
    fn every_operator() {
        assert_eq!(
            kinds(
                "( ) [ ] { } : , ; + - * / | & < > = . % == != <= >= ~ ^ << >> ** += -= *= /= %= &= |= ^= <<= >>= **= // //= @ @= -> ... :="
            ),
            "Lpar Rpar Lsqb Rsqb Lbrace Rbrace Colon Comma Semi Plus Minus Star Slash Vbar Amper Less Greater Equal Dot Percent EqEqual NotEqual LessEqual GreaterEqual Tilde Circumflex LeftShift RightShift DoubleStar PlusEqual MinEqual StarEqual SlashEqual PercentEqual AmperEqual VbarEqual CircumflexEqual LeftShiftEqual RightShiftEqual DoubleStarEqual DoubleSlash DoubleSlashEqual At AtEqual Rarrow Ellipsis ColonEqual Newline EndOfFile"
        );
    }

    fn compare_punctuation(source: &[u8]) {
        let mut fast = super::empty_state::<true>(source.len());
        let mut slow = super::empty_state::<false>(source.len());
        let a = super::lex_token(source, &mut fast);
        let b = super::lex_operator(source, &mut slow);
        assert_eq!(a.map_err(failure), b.map_err(failure));
        assert_eq!(fast.pos, slow.pos);
        assert_eq!(fast.line_has_token, slow.line_has_token);
        assert_eq!(fast.depth, slow.depth);
        assert_eq!(fast.brackets, slow.brackets);
        assert_eq!(fast.tokens.len(), slow.tokens.len());
        if let Some(expected) = slow.tokens.get(0) {
            let actual = fast.tokens.get(0).unwrap();
            assert!(actual.kind == expected.kind);
            assert_eq!(actual.range.start, expected.range.start);
            assert_eq!(actual.range.end, expected.range.end);
        }
    }

    #[test]
    fn common_punctuation_agrees_with_operator_dispatch() {
        for &first in b",()[]:=" {
            compare_punctuation(&[first]);
            for second in 0..=u8::MAX {
                compare_punctuation(&[first, second]);
                compare_punctuation(&[first, second, b'=']);
            }
        }
    }

    #[test]
    fn common_punctuation_preserves_field_context_and_byte_offsets() {
        assert_eq!(
            kinds("t'{f(x, a[b:c])==y:>{n}}'"),
            "TstringStart Lbrace Name Lpar Name Comma Name Lsqb Name Colon Name Rsqb Rpar EqEqual Name Colon TstringMiddle Lbrace Name Rbrace Rbrace TstringEnd Newline EndOfFile"
        );
        assert_eq!(lex("f'{λ[1)}'"), "UnmatchedBracket 7\n");
        assert_eq!(
            lex("λ,==="),
            "Name 0..2\nComma 2..3\nEqEqual 3..5\nEqual 5..6\nNewline 6..6\nEndOfFile 6..6\n"
        );
    }

    #[test]
    fn longest_operator_wins() {
        assert_eq!(
            lex("a**=b//=c<<=d>>=e"),
            "Name 0..1\nDoubleStarEqual 1..4\nName 4..5\nDoubleSlashEqual 5..8\nName 8..9\nLeftShiftEqual 9..12\nName 12..13\nRightShiftEqual 13..16\nName 16..17\nNewline 17..17\nEndOfFile 17..17\n"
        );
        assert_eq!(
            kinds("a->b:=c!=d<=e>=f"),
            "Name Rarrow Name ColonEqual Name NotEqual Name LessEqual Name GreaterEqual Name Newline EndOfFile"
        );
        assert_eq!(
            kinds("a**-b//c"),
            "Name DoubleStar Minus Name DoubleSlash Name Newline EndOfFile"
        );
    }

    #[test]
    fn dots_group_by_three() {
        assert_eq!(kinds(".."), "Dot Dot Newline EndOfFile");
        assert_eq!(kinds("...."), "Ellipsis Dot Newline EndOfFile");
        assert_eq!(kinds("......"), "Ellipsis Ellipsis Newline EndOfFile");
    }

    #[test]
    fn operators_at_the_end_of_input() {
        assert_eq!(kinds("*"), "Star Newline EndOfFile");
        assert_eq!(kinds("**"), "DoubleStar Newline EndOfFile");
        assert_eq!(kinds("<<"), "LeftShift Newline EndOfFile");
        assert_eq!(kinds("-"), "Minus Newline EndOfFile");
        assert_eq!(kinds(".."), "Dot Dot Newline EndOfFile");
    }

    #[test]
    fn lone_exclamation_is_an_error() {
        assert_eq!(lex("a ! b"), "UnexpectedByte 2\n");
        assert_eq!(lex("!a"), "UnexpectedByte 0\n");
        assert_eq!(lex("a !"), "UnexpectedByte 2\n");
        assert_eq!(
            kinds("a !== b"),
            "Name NotEqual Equal Name Newline EndOfFile"
        );
    }

    #[test]
    fn less_greater_is_two_tokens() {
        assert_eq!(
            lex("a <> b"),
            "Name 0..1\nLess 2..3\nGreater 3..4\nName 5..6\nNewline 6..6\nEndOfFile 6..6\n"
        );
    }

    #[test]
    fn every_hard_keyword() {
        assert_eq!(
            kinds(
                "False None True and as assert async await break class continue def del elif else except finally for from global if import in is lambda nonlocal not or pass raise return try while with yield"
            ),
            "KwFalse KwNone KwTrue KwAnd KwAs KwAssert KwAsync KwAwait KwBreak KwClass KwContinue KwDef KwDel KwElif KwElse KwExcept KwFinally KwFor KwFrom KwGlobal KwIf KwImport KwIn KwIs KwLambda KwNonlocal KwNot KwOr KwPass KwRaise KwReturn KwTry KwWhile KwWith KwYield Newline EndOfFile"
        );
    }

    #[test]
    fn keyword_ranges_cover_the_word() {
        assert_eq!(lex("pass"), "KwPass 0..4\nNewline 4..4\nEndOfFile 4..4\n");
    }

    #[test]
    fn soft_keywords_stay_names() {
        assert_eq!(
            kinds("match case type _"),
            "Name Name Name Name Newline EndOfFile"
        );
    }

    #[test]
    fn keyword_prefixes_and_suffixes_stay_names() {
        assert_eq!(
            kinds(
                "passx Truex xpass _if if_ iff i Nonee Non true none PASS el elsee nonlocals continu awaited"
            ),
            "Name Name Name Name Name Name Name Name Name Name Name Name Name Name Name Name Name Newline EndOfFile"
        );
    }

    fn number(source: &str) -> String {
        lex(source)
    }

    fn one_number(source: &str) -> String {
        let end = source.len();
        format!("Number 0..{end}\nNewline {end}..{end}\nEndOfFile {end}..{end}\n")
    }

    #[test]
    fn decimal_integers_with_single_underscores() {
        for source in ["7", "1234567890", "1_000_000", "9_9"] {
            assert_eq!(number(source), one_number(source), "{source}");
        }
    }

    #[test]
    fn zero_may_repeat_but_a_non_zero_decimal_has_no_leading_zero() {
        for source in ["0", "00", "0_0", "000_0"] {
            assert_eq!(number(source), one_number(source), "{source}");
        }
        assert_eq!(number("012"), "UnexpectedByte 0\n");
        assert_eq!(number("0_5"), "UnexpectedByte 0\n");
    }

    #[test]
    fn binary_octal_and_hexadecimal_integers() {
        for source in [
            "0b1010",
            "0B1",
            "0b_1_0",
            "0o17",
            "0O7",
            "0o_7_7",
            "0x1F",
            "0XdeadBEEF",
            "0x_ff_ff",
        ] {
            assert_eq!(number(source), one_number(source), "{source}");
        }
    }

    #[test]
    fn a_base_prefix_needs_a_digit_of_its_base() {
        assert_eq!(number("0x"), "UnexpectedByte 2\n");
        assert_eq!(number("0x_"), "UnexpectedByte 3\n");
        assert_eq!(number("0b12"), "UnexpectedByte 3\n");
        assert_eq!(number("0b2"), "UnexpectedByte 2\n");
        assert_eq!(number("0o8"), "UnexpectedByte 2\n");
        assert_eq!(number("0o78"), "UnexpectedByte 3\n");
        assert_eq!(number("0x1g"), "UnexpectedByte 3\n");
    }

    #[test]
    fn an_underscore_must_sit_between_digits() {
        assert_eq!(number("1__0"), "UnexpectedByte 1\n");
        assert_eq!(number("0_"), "UnexpectedByte 1\n");
        assert_eq!(number("1_"), "UnexpectedByte 1\n");
        assert_eq!(number("0b1_"), "UnexpectedByte 3\n");
        assert_eq!(number("0x__1"), "UnexpectedByte 3\n");
    }

    #[test]
    fn floats() {
        for source in [
            "1.",
            ".5",
            "1.5e-3",
            "1e10",
            "1E+5",
            "1_0.0_1e1_0",
            "012.5",
            "09.5",
            "1.e5",
            "012e1",
            "0.0",
            "00.",
        ] {
            assert_eq!(number(source), one_number(source), "{source}");
        }
    }

    #[test]
    fn an_exponent_needs_digits() {
        assert_eq!(number("1e"), "UnexpectedByte 1\n");
        assert_eq!(number("1e+"), "UnexpectedByte 3\n");
        assert_eq!(number("1e-x"), "UnexpectedByte 3\n");
        assert_eq!(number("0e"), "UnexpectedByte 1\n");
        assert_eq!(number("1e5e"), "UnexpectedByte 3\n");
    }

    #[test]
    fn imaginary_numbers() {
        for source in ["1j", "1.5J", ".5j", "0j", "012j", "0_5j", "1e5j", "1.j"] {
            assert_eq!(number(source), one_number(source), "{source}");
        }
        assert_eq!(number("1j2"), "UnexpectedByte 2\n");
        assert_eq!(number("0x1j"), "UnexpectedByte 3\n");
    }

    #[test]
    fn a_name_character_after_a_number_is_an_error() {
        assert_eq!(number("1abc"), "UnexpectedByte 1\n");
        assert_eq!(number("1as"), "UnexpectedByte 1\n");
        assert_eq!(number("1lambda"), "UnexpectedByte 1\n");
        assert_eq!(number("1_if"), "UnexpectedByte 1\n");
        assert_eq!(number("1.5x"), "UnexpectedByte 3\n");
        assert_eq!(number("1._5"), "UnexpectedByte 2\n");
        assert_eq!(number("1andy"), "UnexpectedByte 1\n");
        assert_eq!(number("1fork"), "UnexpectedByte 1\n");
    }

    #[test]
    fn some_keywords_may_follow_a_number_directly() {
        assert_eq!(
            kinds("1if x else 2"),
            "Number KwIf Name KwElse Number Newline EndOfFile"
        );
        assert_eq!(
            kinds("[1for y in z]"),
            "Lsqb Number KwFor Name KwIn Name Rsqb Newline EndOfFile"
        );
        assert_eq!(kinds("1or 2"), "Number KwOr Number Newline EndOfFile");
        assert_eq!(
            kinds("0x1if 1 else 2"),
            "Number KwIf Number KwElse Number Newline EndOfFile"
        );
        assert_eq!(kinds("1and 2"), "Number KwAnd Number Newline EndOfFile");
        assert_eq!(kinds("1in x"), "Number KwIn Name Newline EndOfFile");
        assert_eq!(kinds("1is x"), "Number KwIs Name Newline EndOfFile");
        assert_eq!(
            kinds("1not in x"),
            "Number KwNot KwIn Name Newline EndOfFile"
        );
        assert_eq!(kinds("1else"), "Number KwElse Newline EndOfFile");
        assert_eq!(kinds("1ifx"), "Number Name Newline EndOfFile");
        assert_eq!(kinds("0x1for"), "Number KwOr Newline EndOfFile");
    }

    #[test]
    fn a_dot_before_a_digit_starts_a_number() {
        assert_eq!(
            lex("1..real"),
            "Number 0..2\nDot 2..3\nName 3..7\nNewline 7..7\nEndOfFile 7..7\n"
        );
        assert_eq!(kinds("x.y"), "Name Dot Name Newline EndOfFile");
        assert_eq!(kinds("..."), "Ellipsis Newline EndOfFile");
        assert_eq!(kinds("....5"), "Ellipsis Number Newline EndOfFile");
        assert_eq!(
            kinds("x[1:.5]"),
            "Name Lsqb Number Colon Number Rsqb Newline EndOfFile"
        );
    }

    fn one_name(source: &str) -> String {
        let end = source.len();
        format!("Name 0..{end}\nNewline {end}..{end}\nEndOfFile {end}..{end}\n")
    }

    #[test]
    fn every_ascii_name_start_can_continue_across_unicode() {
        for first in ('a'..='z').chain('A'..='Z').chain(['_']) {
            let source = format!("{first}·9_''");
            assert_eq!(
                lex(&source),
                "Name 0..5\nString 5..7\nNewline 7..7\nEndOfFile 7..7\n",
                "{source}"
            );
        }
    }

    #[test]
    fn a_name_starts_with_an_xid_start_character() {
        for source in ["é", "État", "α", "привет", "变量", "𝑥", "𠀀"] {
            assert_eq!(lex(source), one_name(source), "{source}");
        }
    }

    #[test]
    fn a_name_may_start_with_an_underscore_before_non_ascii() {
        assert_eq!(lex("_é"), one_name("_é"));
        assert_eq!(lex("__привет__"), one_name("__привет__"));
    }

    #[test]
    fn a_name_continues_with_xid_continue_characters() {
        for source in ["café", "a·", "a\u{301}", "x\u{301}y", "x٣", "名前2", "a𝑥b"] {
            assert_eq!(lex(source), one_name(source), "{source}");
        }
    }

    #[test]
    fn other_id_start_characters_start_a_name() {
        assert_eq!(lex("℘"), one_name("℘"));
        assert_eq!(lex("℮"), one_name("℮"));
    }

    #[test]
    fn a_continue_only_character_cannot_start_a_name() {
        assert_eq!(lex("·a"), "UnexpectedByte 0\n");
        assert_eq!(lex("\u{301}a"), "UnexpectedByte 0\n");
        assert_eq!(lex("٣"), "UnexpectedByte 0\n");
        assert_eq!(lex("x = ·"), "UnexpectedByte 4\n");
    }

    #[test]
    fn a_non_identifier_character_is_an_error() {
        assert_eq!(lex("€ = 1"), "UnexpectedByte 0\n");
        assert_eq!(lex("a€ = 1"), "UnexpectedByte 1\n");
        assert_eq!(lex("x\u{a0}= 1"), "UnexpectedByte 1\n");
    }

    #[test]
    fn start_table_chunk_boundaries() {
        assert_eq!(lex("\u{b82}"), "UnexpectedByte 0\n");
        assert_eq!(lex("\u{b83}"), one_name("\u{b83}"));
        assert_eq!(lex("\u{175f}"), "UnexpectedByte 0\n");
        assert_eq!(lex("\u{1760}"), one_name("\u{1760}"));
        assert_eq!(lex("\u{a4ff}"), "UnexpectedByte 0\n");
        assert_eq!(lex("\u{a500}"), one_name("\u{a500}"));
    }

    #[test]
    fn continue_table_chunk_boundaries() {
        assert_eq!(lex("a\u{ae5}"), "UnexpectedByte 1\n");
        assert_eq!(lex("a\u{ae6}"), one_name("a\u{ae6}"));
        assert_eq!(lex("a\u{f3d}"), "UnexpectedByte 1\n");
        assert_eq!(lex("a\u{f3e}"), one_name("a\u{f3e}"));
        assert_eq!(lex("a\u{200b}"), "UnexpectedByte 1\n");
        assert_eq!(lex("a\u{200c}"), one_name("a\u{200c}"));
    }

    #[test]
    fn a_byte_order_mark_or_line_separator_inside_a_line_is_an_error() {
        assert_eq!(lex("a\u{feff}b"), "UnexpectedByte 1\n");
        assert_eq!(lex("a = 1\u{feff}"), "UnexpectedByte 5\n");
        assert_eq!(lex("a\u{2028}b"), "UnexpectedByte 1\n");
        assert_eq!(lex("a = 1\u{2028}"), "UnexpectedByte 5\n");
    }

    #[test]
    fn invalid_utf8_is_an_error() {
        assert_eq!(lex_bytes(b"x\xff"), "UnexpectedByte 1\n");
        assert_eq!(lex_bytes(b"\x80"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"x\xc3"), "UnexpectedByte 1\n");
        assert_eq!(lex_bytes(b"\xc3x"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xe5\x8f"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xf0\x9d\x91"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xc0\x80"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xc1\xbf"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xe0\x80\xaf"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xf0\x80\x80\xaf"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"a\xed\xa0\x80"), "UnexpectedByte 1\n");
        assert_eq!(lex_bytes(b"\xf4\x90\x80\x80"), "UnexpectedByte 0\n");
        assert_eq!(lex_bytes(b"\xf5\x80\x80\x80"), "UnexpectedByte 0\n");
    }

    #[test]
    fn a_byte_order_mark_at_the_start_is_a_token() {
        assert_eq!(
            lex("\u{feff}x\n"),
            "ByteOrderMark 0..3\nName 3..4\nNewline 4..5\nEndOfFile 5..5\n"
        );
        assert_eq!(lex("\u{feff}"), "ByteOrderMark 0..3\nEndOfFile 3..3\n");
        assert_eq!(
            lex("\u{feff}\n"),
            "ByteOrderMark 0..3\nNonLogicalNewline 3..4\nEndOfFile 4..4\n"
        );
        assert_eq!(
            lex("\u{feff}  x"),
            "ByteOrderMark 0..3\nIndent 3..5\nName 5..6\nNewline 6..6\nDedent 6..6\nEndOfFile 6..6\n"
        );
    }

    #[test]
    fn a_byte_order_mark_after_the_start_is_an_error() {
        assert_eq!(lex("\u{feff}\u{feff}x"), "UnexpectedByte 3\n");
        assert_eq!(lex("\n\u{feff}x"), "UnexpectedByte 1\n");
        assert_eq!(lex_bytes(b"\xef\xbb"), "UnexpectedByte 0\n");
    }

    #[test]
    fn a_null_byte_is_an_error_anywhere() {
        assert_eq!(lex_bytes(b"x = 1\x00\n"), "NullByte 5\n");
        assert_eq!(lex_bytes(b"# \x00\n"), "NullByte 2\n");
        assert_eq!(lex_bytes(b"'\x00'\n"), "NullByte 1\n");
        assert_eq!(lex_bytes(b"b'''\x00'''\n"), "NullByte 4\n");
        assert_eq!(lex_bytes(b"f'{x}\x00'\n"), "NullByte 5\n");
        assert_eq!(lex_bytes(b"\x00"), "NullByte 0\n");
        assert_eq!(lex_bytes(b"\xef\xbb\xbf\x00"), "NullByte 3\n");
    }

    #[test]
    fn comments_must_be_valid_utf8() {
        assert_eq!(lex_bytes(b"# \xff\n"), "UnexpectedByte 2\n");
        assert_eq!(lex_bytes(b"x  # \xc0\x80\n"), "UnexpectedByte 5\n");
        assert_eq!(lex_bytes(b"# \xed\xa0\x80"), "UnexpectedByte 2\n");
        assert_eq!(lex_bytes(b"# \xe2\x82"), "UnexpectedByte 2\n");
        assert_eq!(
            lex("# é € 𝑥\n"),
            "Comment 0..13\nNonLogicalNewline 13..14\nEndOfFile 14..14\n"
        );
    }

    #[test]
    fn a_declaration_of_utf8_is_accepted_in_any_spelling() {
        for name in [
            "utf-8",
            "UTF-8",
            "utf_8",
            "Utf_8",
            "utf8",
            "UTF8",
            "utf-8-unix",
            "utf_8_sig",
            "UTF-8-",
            "utf-8-whatever-follows",
        ] {
            let source = format!("# coding: {name}\nx\n");
            assert_eq!(
                kinds(&source),
                "Comment NonLogicalNewline Name Newline EndOfFile",
                "{name}"
            );
        }
    }

    #[test]
    fn codec_aliases_require_an_unmarked_source() {
        for name in [
            "u8",
            "utf",
            "utf-",
            "Utf--8",
            "utf___8",
            "Utf8_",
            "cp65001",
            "utf8_ucs2",
            "UTF8.ucs4",
            "-_UTF8--UCS2_",
            "--UTF__8--SIG_",
            "_Cp65001-",
            "__U8__",
        ] {
            let source = format!("# coding: {name}\nx\n");
            assert_eq!(
                kinds(&source),
                "Comment NonLogicalNewline Name Newline EndOfFile",
                "{name}"
            );
            let marked = format!("\u{feff}{source}");
            assert_eq!(kinds(&marked), "UnsupportedEncoding 13\n", "{name}");
        }
    }

    #[test]
    fn a_declaration_of_any_other_encoding_is_an_error() {
        for name in [
            "latin-1",
            "ascii",
            "bogus",
            "u_8",
            "utf.8",
            "utf8_sig",
            "utf8..ucs2",
            "utf8.-ucs2",
            "utf8_ucs3",
            "utf--8-nope",
            "cp-65001",
            "cp65000",
            "utf-8.x",
            "utf-8x",
            "utf-16",
            "utf8-unix",
            "xutf-8",
        ] {
            let source = format!("# coding: {name}\nx\n");
            assert_eq!(kinds(&source), "UnsupportedEncoding 10\n", "{name}");
        }
    }

    #[test]
    fn the_declaration_follows_cpythons_pattern() {
        assert_eq!(lex("# -*- coding: latin-1 -*-"), "UnsupportedEncoding 14\n");
        assert_eq!(lex("#coding=latin-1"), "UnsupportedEncoding 8\n");
        assert_eq!(lex("#coding:\t latin-1"), "UnsupportedEncoding 10\n");
        assert_eq!(lex(" \t\x0c# coding: latin-1"), "UnsupportedEncoding 13\n");
        assert_eq!(
            lex("# vim: set fileencoding=latin-1 :"),
            "UnsupportedEncoding 24\n"
        );
        assert_eq!(lex("# codingx coding: latin-1"), "UnsupportedEncoding 18\n");
        assert_eq!(
            lex("# coding: \n"),
            "Comment 0..10\nNonLogicalNewline 10..11\nEndOfFile 11..11\n"
        );
        assert_eq!(
            kinds("# CODING: latin-1"),
            "Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("# coding latin-1"),
            "Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("# coding:\x0clatin-1"),
            "Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("# coding: utf-8é"),
            "Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(lex("# coding: latin-1é"), "UnsupportedEncoding 10\n");
    }

    #[test]
    fn a_declaration_on_line_two_counts_after_a_blank_or_comment_line() {
        assert_eq!(lex("\n# coding: latin-1\n"), "UnsupportedEncoding 11\n");
        assert_eq!(
            lex(" \t\x0c\n# coding: latin-1\n"),
            "UnsupportedEncoding 14\n"
        );
        assert_eq!(
            lex("#!python\n# coding: latin-1\n"),
            "UnsupportedEncoding 19\n"
        );
        assert_eq!(
            lex("# coding: \n# coding: latin-1\n"),
            "UnsupportedEncoding 21\n"
        );
        assert_eq!(lex("\r\n# coding: latin-1\n"), "UnsupportedEncoding 12\n");
    }

    #[test]
    fn a_carriage_return_does_not_end_the_declaration_line() {
        assert_eq!(lex("# x\r# coding: latin-1\n"), "UnsupportedEncoding 14\n");
        assert_eq!(
            kinds("x\r# coding: latin-1\n"),
            "Name Newline Comment NonLogicalNewline EndOfFile"
        );
    }

    #[test]
    fn a_declaration_anywhere_else_is_ignored() {
        assert_eq!(
            kinds("x\n# coding: latin-1\n"),
            "Name Newline Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("\n\n# coding: latin-1\n"),
            "NonLogicalNewline NonLogicalNewline Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("x = '# coding: latin-1'\n"),
            "Name Equal String Newline EndOfFile"
        );
        assert_eq!(
            kinds("x  # coding: latin-1\n"),
            "Name Comment Newline EndOfFile"
        );
        assert_eq!(
            kinds("\\\n# coding: latin-1\n"),
            "Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("# coding: utf-8\n# coding: latin-1\n"),
            "Comment NonLogicalNewline Comment NonLogicalNewline EndOfFile"
        );
    }

    #[test]
    fn a_byte_order_mark_allows_only_the_utf_8_spelling() {
        assert_eq!(
            kinds("\u{feff}# coding: utf-8\n"),
            "ByteOrderMark Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(
            kinds("\u{feff}#!python\n# coding: UTF_8_sig\n"),
            "ByteOrderMark Comment NonLogicalNewline Comment NonLogicalNewline EndOfFile"
        );
        assert_eq!(lex("\u{feff}# coding: utf8\n"), "UnsupportedEncoding 13\n");
        assert_eq!(
            lex("\u{feff}# coding: latin-1\n"),
            "UnsupportedEncoding 13\n"
        );
        assert_eq!(
            lex("\u{feff}\n# coding: latin-1\n"),
            "UnsupportedEncoding 14\n"
        );
    }

    #[test]
    fn a_keyword_followed_by_non_ascii_is_one_name() {
        for source in ["ifé", "foré", "Noneé", "notα", "éif", "passß"] {
            assert_eq!(lex(source), one_name(source), "{source}");
        }
    }

    #[test]
    fn names_are_not_normalised() {
        assert_eq!(lex("ﬁ"), one_name("ﬁ"));
        assert_eq!(
            lex("ℌ = ﬁ"),
            "Name 0..3\nEqual 4..5\nName 6..9\nNewline 9..9\nEndOfFile 9..9\n"
        );
    }

    #[test]
    fn ranges_count_bytes_not_characters() {
        assert_eq!(
            lex("é = ü # ä\n"),
            "Name 0..2\nEqual 3..4\nName 5..7\nComment 8..12\nNewline 12..13\nEndOfFile 13..13\n"
        );
    }

    #[test]
    fn a_non_ascii_name_character_ends_a_number_before_a_name() {
        assert_eq!(
            number("1é"),
            "Number 0..1\nName 1..3\nNewline 3..3\nEndOfFile 3..3\n"
        );
        assert_eq!(
            number("0x1é"),
            "Number 0..3\nName 3..5\nNewline 5..5\nEndOfFile 5..5\n"
        );
        assert_eq!(
            number("1.5é"),
            "Number 0..3\nName 3..5\nNewline 5..5\nEndOfFile 5..5\n"
        );
        assert_eq!(number("1.5€"), "UnexpectedByte 3\n");
        assert_eq!(number("1andé"), "UnexpectedByte 1\n");
        assert_eq!(kinds("1ifé"), "Number Name Newline EndOfFile");
    }

    fn one_string(source: &str) -> String {
        let end = source.len();
        format!("String 0..{end}\nNewline {end}..{end}\nEndOfFile {end}..{end}\n")
    }

    #[test]
    fn a_string_covers_its_quotes() {
        for source in ["'a'", "\"a\"", "''", "\"\"", "'\"'", "\"'\""] {
            assert_eq!(lex(source), one_string(source), "{source}");
        }
    }

    #[test]
    fn every_prefix_in_any_case_is_part_of_the_string() {
        for source in [
            "r'a'", "R'a'", "u'a'", "U'a'", "b'a'", "B'a'", "br'a'", "bR'a'", "Br'a'", "BR'a'",
            "rb'a'", "rB'a'", "Rb'a'", "RB'a'", "b\"a\"",
        ] {
            assert_eq!(lex(source), one_string(source), "{source}");
        }
    }

    #[test]
    fn u_combines_with_no_other_prefix() {
        for source in ["ub''", "bu''", "ur''", "Ru''", "bru''", "ubr''"] {
            assert_eq!(lex(source), "UnexpectedByte 0\n", "{source}");
        }
        assert_eq!(lex("x = uR''"), "UnexpectedByte 4\n");
    }

    #[test]
    fn a_repeated_prefix_letter_makes_a_name_before_the_string() {
        assert_eq!(
            lex("bb''"),
            "Name 0..2\nString 2..4\nNewline 4..4\nEndOfFile 4..4\n"
        );
        assert_eq!(
            lex("rbr''"),
            "Name 0..3\nString 3..5\nNewline 5..5\nEndOfFile 5..5\n"
        );
        assert_eq!(kinds("x''"), "Name String Newline EndOfFile");
        assert_eq!(kinds("uu''"), "Name String Newline EndOfFile");
    }

    #[test]
    fn prefix_letters_without_a_quote_are_a_name() {
        for source in ["rb", "ub", "bru", "f", "rf", "b_", "bé"] {
            assert_eq!(lex(source), one_name(source), "{source}");
        }
    }

    #[test]
    fn a_prefix_inside_a_name_does_not_start_a_string() {
        for source in ["xf''", "éR''", "_t''", "rβf''", "True_b''"] {
            assert_eq!(kinds(source), "Name String Newline EndOfFile", "{source}");
        }
    }

    #[test]
    fn f_and_t_prefixes_mixed_with_other_letters_are_errors() {
        for source in [
            "fb''", "bf''", "ft''", "tf''", "fu''", "uf''", "tb''", "Bt''", "frb''", "rtf''",
        ] {
            assert_eq!(lex(source), "UnexpectedByte 0\n", "{source}");
        }
    }

    #[test]
    fn every_f_and_t_prefix_in_any_case() {
        for prefix in ["f", "F", "fr", "fR", "Fr", "FR", "rf", "rF", "Rf", "RF"] {
            let source = format!("{prefix}''");
            assert_eq!(
                kinds(&source),
                "FstringStart FstringEnd Newline EndOfFile",
                "{source}"
            );
        }
        for prefix in ["t", "T", "tr", "tR", "Tr", "TR", "rt", "rT", "Rt", "RT"] {
            let source = format!("{prefix}''");
            assert_eq!(
                kinds(&source),
                "TstringStart TstringEnd Newline EndOfFile",
                "{source}"
            );
        }
    }

    #[test]
    fn an_fstring_is_start_middles_fields_and_end() {
        assert_eq!(
            lex("f'a{x}b'"),
            "FstringStart 0..2\nFstringMiddle 2..3\nLbrace 3..4\nName 4..5\nRbrace 5..6\nFstringMiddle 6..7\nFstringEnd 7..8\nNewline 8..8\nEndOfFile 8..8\n"
        );
        assert_eq!(
            lex("rf\"\"\"{x}\"\"\""),
            "FstringStart 0..5\nLbrace 5..6\nName 6..7\nRbrace 7..8\nFstringEnd 8..11\nNewline 11..11\nEndOfFile 11..11\n"
        );
    }

    #[test]
    fn a_tstring_uses_the_tstring_kinds() {
        assert_eq!(
            lex("t'a{x}b'"),
            "TstringStart 0..2\nTstringMiddle 2..3\nLbrace 3..4\nName 4..5\nRbrace 5..6\nTstringMiddle 6..7\nTstringEnd 7..8\nNewline 8..8\nEndOfFile 8..8\n"
        );
        assert_eq!(
            kinds("t'{f'{x}'}'"),
            "TstringStart Lbrace FstringStart Lbrace Name Rbrace FstringEnd Rbrace TstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn spaces_in_the_text_belong_to_the_middle() {
        assert_eq!(
            lex("f' a { x } b '"),
            "FstringStart 0..2\nFstringMiddle 2..5\nLbrace 5..6\nName 7..8\nRbrace 9..10\nFstringMiddle 10..13\nFstringEnd 13..14\nNewline 14..14\nEndOfFile 14..14\n"
        );
    }

    #[test]
    fn doubled_braces_are_literal_text() {
        assert_eq!(
            lex("f'a{{b}}c'"),
            "FstringStart 0..2\nFstringMiddle 2..9\nFstringEnd 9..10\nNewline 10..10\nEndOfFile 10..10\n"
        );
        assert_eq!(
            lex("f'{{{x}}}'"),
            "FstringStart 0..2\nFstringMiddle 2..4\nLbrace 4..5\nName 5..6\nRbrace 6..7\nFstringMiddle 7..9\nFstringEnd 9..10\nNewline 10..10\nEndOfFile 10..10\n"
        );
    }

    #[test]
    fn a_single_closing_brace_in_the_text_is_an_error() {
        assert_eq!(lex("f'a}b'"), "UnexpectedByte 3\n");
        assert_eq!(lex("f'{x}}'"), "UnexpectedByte 5\n");
    }

    #[test]
    fn an_empty_field_is_two_braces() {
        assert_eq!(
            kinds("f'{}'"),
            "FstringStart Lbrace Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn a_conversion_is_an_exclamation_and_a_name() {
        assert_eq!(
            lex("f'{x!r}'"),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nExclamation 4..5\nName 5..6\nRbrace 6..7\nFstringEnd 7..8\nNewline 8..8\nEndOfFile 8..8\n"
        );
        assert_eq!(
            kinds("f'{x(!y)}'"),
            "FstringStart Lbrace Name Lpar Exclamation Name Rpar Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn not_equal_inside_a_field_is_one_token() {
        assert_eq!(
            kinds("f'{x!=y}'"),
            "FstringStart Lbrace Name NotEqual Name Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn an_exclamation_outside_a_field_is_still_an_error() {
        assert_eq!(lex("f'{x}' ! y"), "UnexpectedByte 7\n");
        assert_eq!(
            lex("f'!'"),
            "FstringStart 0..2\nFstringMiddle 2..3\nFstringEnd 3..4\nNewline 4..4\nEndOfFile 4..4\n"
        );
    }

    #[test]
    fn the_debug_equal_is_an_equal_token() {
        assert_eq!(
            kinds("f'{x=}'"),
            "FstringStart Lbrace Name Equal Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(
            kinds("f'{x = !r}'"),
            "FstringStart Lbrace Name Equal Exclamation Name Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(
            kinds("f'{x=:>3}'"),
            "FstringStart Lbrace Name Equal Colon FstringMiddle Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn a_colon_at_field_level_starts_the_format_spec() {
        assert_eq!(
            lex("f'{x:>10}'"),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nColon 4..5\nFstringMiddle 5..8\nRbrace 8..9\nFstringEnd 9..10\nNewline 10..10\nEndOfFile 10..10\n"
        );
        assert_eq!(
            lex("f'{x:=1}'"),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nColon 4..5\nFstringMiddle 5..7\nRbrace 7..8\nFstringEnd 8..9\nNewline 9..9\nEndOfFile 9..9\n"
        );
        assert_eq!(
            kinds("f'{x:}'"),
            "FstringStart Lbrace Name Colon Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(
            kinds("f'{lambda v:1}'"),
            "FstringStart Lbrace KwLambda Name Colon FstringMiddle Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn a_colon_inside_brackets_in_a_field_is_ordinary() {
        assert_eq!(
            kinds("f'{x[1:2]}'"),
            "FstringStart Lbrace Name Lsqb Number Colon Number Rsqb Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(
            kinds("f'{(y:=1)}'"),
            "FstringStart Lbrace Lpar Name ColonEqual Number Rpar Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(
            kinds("f'{ {1:2} }'"),
            "FstringStart Lbrace Lbrace Number Colon Number Rbrace Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn a_format_spec_holds_nested_fields() {
        assert_eq!(
            lex("f'{x:{w}.{p}}'"),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nColon 4..5\nLbrace 5..6\nName 6..7\nRbrace 7..8\nFstringMiddle 8..9\nLbrace 9..10\nName 10..11\nRbrace 11..12\nRbrace 12..13\nFstringEnd 13..14\nNewline 14..14\nEndOfFile 14..14\n"
        );
        assert_eq!(
            kinds("f'{x:{y:{z}}}'"),
            "FstringStart Lbrace Name Colon Lbrace Name Colon Lbrace Name Rbrace Rbrace Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn braces_open_a_field_at_the_start_of_a_format_spec() {
        assert_eq!(
            kinds("f'{x:{{}}}'"),
            "FstringStart Lbrace Name Colon Lbrace Lbrace Rbrace Rbrace Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(lex("f'{x:}}'"), "UnexpectedByte 6\n");
        assert_eq!(lex("f'{x:{{b}'"), "UnexpectedByte 9\n");
    }

    #[test]
    fn doubled_open_braces_are_text_after_a_nested_field() {
        assert_eq!(
            lex("f'{x:{y}a{{b}'"),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nColon 4..5\nLbrace 5..6\nName 6..7\nRbrace 7..8\nFstringMiddle 8..12\nRbrace 12..13\nFstringEnd 13..14\nNewline 14..14\nEndOfFile 14..14\n"
        );
        assert_eq!(
            kinds("f'{x:{y}{{1}}}'"),
            "FstringStart Lbrace Name Colon Lbrace Name Rbrace FstringMiddle Rbrace FstringMiddle FstringEnd Newline EndOfFile"
        );
        assert_eq!(
            kinds("f'{x:{y:{z}}{{}'"),
            "FstringStart Lbrace Name Colon Lbrace Name Colon Lbrace Name Rbrace Rbrace FstringMiddle Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(lex("f'{x:{y}a{{b}}c}'"), "UnexpectedByte 13\n");
    }

    #[test]
    fn format_specs_nest_three_fields_deep() {
        assert_eq!(
            kinds("f'{x:{y:{z}}}'"),
            "FstringStart Lbrace Name Colon Lbrace Name Colon Lbrace Name Rbrace Rbrace Rbrace FstringEnd Newline EndOfFile"
        );
        assert_eq!(lex("f'{x:{y:{z:{w}}}}'"), "TooManyNestedFields 11\n");
    }

    #[test]
    fn a_field_may_reuse_the_enclosing_quote() {
        assert_eq!(
            lex("f'{'a'}'"),
            "FstringStart 0..2\nLbrace 2..3\nString 3..6\nRbrace 6..7\nFstringEnd 7..8\nNewline 8..8\nEndOfFile 8..8\n"
        );
        assert_eq!(
            kinds("f'{'\\n'.join(y)}'"),
            "FstringStart Lbrace String Dot Name Lpar Name Rpar Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn fstrings_nest_inside_fields() {
        assert_eq!(
            lex("f'{f'{x}'}'"),
            "FstringStart 0..2\nLbrace 2..3\nFstringStart 3..5\nLbrace 5..6\nName 6..7\nRbrace 7..8\nFstringEnd 8..9\nRbrace 9..10\nFstringEnd 10..11\nNewline 11..11\nEndOfFile 11..11\n"
        );
    }

    #[test]
    fn line_ends_inside_a_field_are_non_logical() {
        assert_eq!(
            lex("f'{x\n+1}'\n"),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nNonLogicalNewline 4..5\nPlus 5..6\nNumber 6..7\nRbrace 7..8\nFstringEnd 8..9\nNewline 9..10\nEndOfFile 10..10\n"
        );
    }

    #[test]
    fn comments_inside_a_field() {
        assert_eq!(
            lex("f'''{x # c\n}'''"),
            "FstringStart 0..4\nLbrace 4..5\nName 5..6\nComment 7..10\nNonLogicalNewline 10..11\nRbrace 11..12\nFstringEnd 12..15\nNewline 15..15\nEndOfFile 15..15\n"
        );
        assert_eq!(
            kinds("f'{x # c\n}'"),
            "FstringStart Lbrace Name Comment NonLogicalNewline Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn a_triple_quoted_fstring_spans_lines() {
        assert_eq!(
            lex("f'''a\nb{x}\nc'''"),
            "FstringStart 0..4\nFstringMiddle 4..7\nLbrace 7..8\nName 8..9\nRbrace 9..10\nFstringMiddle 10..12\nFstringEnd 12..15\nNewline 15..15\nEndOfFile 15..15\n"
        );
        assert_eq!(
            kinds("f'''{x:a\nb}'''"),
            "FstringStart Lbrace Name Colon FstringMiddle Rbrace FstringEnd Newline EndOfFile"
        );
    }

    #[test]
    fn a_line_end_in_single_quoted_text_or_spec_is_an_error() {
        assert_eq!(lex("f'a\nb'"), "UnexpectedByte 1\n");
        assert_eq!(lex("f'{x}\n'"), "UnexpectedByte 1\n");
        assert_eq!(lex("f'{x:a\nb}'"), "UnexpectedByte 6\n");
    }

    #[test]
    fn backslashes_in_the_text() {
        assert_eq!(
            lex("f'\\N{EM DASH}{x}'"),
            "FstringStart 0..2\nFstringMiddle 2..13\nLbrace 13..14\nName 14..15\nRbrace 15..16\nFstringEnd 16..17\nNewline 17..17\nEndOfFile 17..17\n"
        );
        assert_eq!(
            lex("f'\\{x}'"),
            "FstringStart 0..2\nFstringMiddle 2..3\nLbrace 3..4\nName 4..5\nRbrace 5..6\nFstringEnd 6..7\nNewline 7..7\nEndOfFile 7..7\n"
        );
        assert_eq!(
            lex("rf'\\N{x}'"),
            "FstringStart 0..3\nFstringMiddle 3..5\nLbrace 5..6\nName 6..7\nRbrace 7..8\nFstringEnd 8..9\nNewline 9..9\nEndOfFile 9..9\n"
        );
        assert_eq!(
            lex("f'\\'{x}'"),
            "FstringStart 0..2\nFstringMiddle 2..4\nLbrace 4..5\nName 5..6\nRbrace 6..7\nFstringEnd 7..8\nNewline 8..8\nEndOfFile 8..8\n"
        );
        assert_eq!(
            lex("f'a\\\nb'"),
            "FstringStart 0..2\nFstringMiddle 2..6\nFstringEnd 6..7\nNewline 7..7\nEndOfFile 7..7\n"
        );
    }

    #[test]
    fn an_unterminated_fstring_is_an_error_at_the_opening_quote() {
        assert_eq!(lex("x = f'abc"), "UnexpectedByte 5\n");
        assert_eq!(lex("x = f'{y}"), "UnexpectedByte 5\n");
        assert_eq!(lex("x = f'{y"), "UnexpectedByte 5\n");
        assert_eq!(lex("x = f'''a\n"), "UnexpectedByte 5\n");
        assert_eq!(lex("f'\\"), "UnexpectedByte 1\n");
    }

    #[test]
    fn a_closing_bracket_cannot_close_a_field() {
        assert_eq!(lex("f'{x)}'"), "UnmatchedBracket 4\n");
        assert_eq!(lex("f'{x]}'"), "UnmatchedBracket 4\n");
    }

    #[test]
    fn the_closing_quote_inside_a_format_spec_is_an_error() {
        assert_eq!(lex("f'{x:'}'"), "UnexpectedByte 5\n");
    }

    fn nested(levels: usize) -> String {
        let mut source = String::from("x");
        let mut level = 0;
        while level < levels {
            source = format!("f'{{{source}}}'");
            level += 1;
        }
        source
    }

    #[test]
    fn at_most_149_strings_nest() {
        let deepest = nested(149);
        let end = deepest.len();
        let last = end - 1;
        assert!(lex(&deepest).ends_with(&format!(
            "FstringEnd {last}..{end}\nNewline {end}..{end}\nEndOfFile {end}..{end}\n"
        )));
        assert_eq!(lex(&nested(150)), "TooManyNestedStrings 447\n");
    }

    #[test]
    fn triple_quoted_strings_span_lines() {
        assert_eq!(lex("'''a\nb'''"), one_string("'''a\nb'''"));
        assert_eq!(lex("\"\"\"a\r\nb\"\"\""), one_string("\"\"\"a\r\nb\"\"\""));
        assert_eq!(lex("''''''"), one_string("''''''"));
        assert_eq!(lex("'''a''b'''"), one_string("'''a''b'''"));
        assert_eq!(lex("'''\"\"\"'''"), one_string("'''\"\"\"'''"));
    }

    #[test]
    fn line_ends_inside_a_string_are_not_newlines_or_indentation() {
        assert_eq!(
            lex("if x:\n    y = '''a\nb'''\nz\n"),
            "KwIf 0..2\nName 3..4\nColon 4..5\nNewline 5..6\nIndent 6..10\nName 10..11\nEqual 12..13\nString 14..23\nNewline 23..24\nDedent 24..24\nName 24..25\nNewline 25..26\nEndOfFile 26..26\n"
        );
    }

    #[test]
    fn a_backslash_hides_the_next_character() {
        for source in [
            "'a\\'b'",
            "\"a\\\"b\"",
            "'\\\\'",
            "'a\\\nb'",
            "'a\\\r\nb'",
            "'a\\\rb'",
            "'''a\\'''b'''",
            "'\\é'",
        ] {
            assert_eq!(lex(source), one_string(source), "{source}");
        }
    }

    #[test]
    fn a_backslash_hides_the_next_character_in_raw_strings_too() {
        for source in ["r'\\''", "r'a\\\nb'", "rb'\\\\'", "R\"\\\"\""] {
            assert_eq!(lex(source), one_string(source), "{source}");
        }
        assert_eq!(lex("r'\\'"), "UnexpectedByte 1\n");
    }

    #[test]
    fn a_single_quoted_string_may_not_hold_a_raw_line_end() {
        assert_eq!(lex("'a\nb'"), "UnexpectedByte 0\n");
        assert_eq!(lex("x = \"a\rb\""), "UnexpectedByte 4\n");
        assert_eq!(lex("x = 'a\r\nb'"), "UnexpectedByte 4\n");
    }

    #[test]
    fn an_unterminated_string_is_an_error_at_the_opening_quote() {
        assert_eq!(lex("x = 'abc"), "UnexpectedByte 4\n");
        assert_eq!(lex("x = rb'abc\n"), "UnexpectedByte 6\n");
        assert_eq!(lex("x = '''abc\n''"), "UnexpectedByte 4\n");
        assert_eq!(lex("'a\\"), "UnexpectedByte 0\n");
        assert_eq!(lex("'''a''''"), "UnexpectedByte 7\n");
        assert_eq!(lex("''''"), "UnexpectedByte 0\n");
    }

    #[test]
    fn adjacent_strings_are_separate_tokens() {
        assert_eq!(
            lex("'a'b'c'"),
            "String 0..3\nString 3..7\nNewline 7..7\nEndOfFile 7..7\n"
        );
        assert_eq!(
            lex("'a' \"b\""),
            "String 0..3\nString 4..7\nNewline 7..7\nEndOfFile 7..7\n"
        );
    }

    #[test]
    fn a_bytes_literal_holds_only_ascii() {
        assert_eq!(lex("b'é'"), "UnexpectedByte 2\n");
        assert_eq!(lex("rb'\\é'"), "UnexpectedByte 4\n");
        assert_eq!(lex("B'''\n\u{7f}'''"), one_string("B'''\n\u{7f}'''"));
    }

    #[test]
    fn a_str_literal_holds_valid_utf8() {
        for source in ["'é'", "'变量'", "'😀'", "'''é\nü'''"] {
            assert_eq!(lex(source), one_string(source), "{source}");
        }
        assert_eq!(lex_bytes(b"'\xff'"), "UnexpectedByte 1\n");
        assert_eq!(lex_bytes(b"'a\xc3'"), "UnexpectedByte 2\n");
        assert_eq!(lex_bytes(b"'\xed\xa0\x80'"), "UnexpectedByte 1\n");
        assert_eq!(lex_bytes(b"'\\\xff'"), "UnexpectedByte 2\n");
    }

    #[test]
    fn tabs_indent_blocks() {
        assert_eq!(
            lex("if 1:\n\tif 2:\n\t\tx\n\ty\n"),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nIndent 6..7\nKwIf 7..9\nNumber 10..11\nColon 11..12\nNewline 12..13\nIndent 13..15\nName 15..16\nNewline 16..17\nDedent 18..18\nName 18..19\nNewline 19..20\nDedent 20..20\nEndOfFile 20..20\n"
        );
    }

    #[test]
    fn a_tab_advances_the_column_to_the_next_multiple_of_eight() {
        assert_eq!(
            lex("if 1:\n   \tx\n"),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nIndent 6..10\nName 10..11\nNewline 11..12\nDedent 12..12\nEndOfFile 12..12\n"
        );
        assert_eq!(
            lex("if 1:\n\tif 2:\n\t\tx\n    y\n"),
            "InconsistentDedent 21\n"
        );
    }

    #[test]
    fn tabs_and_spaces_that_disagree_about_a_level_line_are_an_error() {
        assert_eq!(lex("if 1:\n\tx\n        y\n"), "InconsistentTabs 17\n");
        assert_eq!(lex("if 1:\n  \tx\n\ty\n"), "InconsistentTabs 12\n");
    }

    #[test]
    fn tabs_and_spaces_that_disagree_about_a_deeper_line_are_an_error() {
        assert_eq!(lex("if 1:\n        x\n\t y\n"), "InconsistentTabs 18\n");
    }

    #[test]
    fn tabs_and_spaces_that_disagree_about_a_shallower_line_are_an_error() {
        assert_eq!(
            lex("if 1:\n        if 2:\n        \tx\n\ty\n"),
            "InconsistentTabs 32\n"
        );
    }

    #[test]
    fn a_form_feed_resets_both_columns() {
        assert_eq!(
            lex("if 1:\n  \u{c}x\n"),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nName 9..10\nNewline 10..11\nEndOfFile 11..11\n"
        );
        assert_eq!(
            lex("if 1:\n\u{c}\tx\n\ty\n"),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nIndent 6..8\nName 8..9\nNewline 9..10\nName 11..12\nNewline 12..13\nDedent 13..13\nEndOfFile 13..13\n"
        );
    }

    #[test]
    fn tabs_and_form_feeds_separate_tokens() {
        assert_eq!(
            lex("x\t=\u{c}1"),
            "Name 0..1\nEqual 2..3\nNumber 4..5\nNewline 5..5\nEndOfFile 5..5\n"
        );
    }

    #[test]
    fn a_backslash_joins_lines() {
        assert_eq!(
            lex("x = 1 + \\\n    2\n"),
            "Name 0..1\nEqual 2..3\nNumber 4..5\nPlus 6..7\nNumber 14..15\nNewline 15..16\nEndOfFile 16..16\n"
        );
        assert_eq!(
            lex("(\\\n)"),
            "Lpar 0..1\nRpar 3..4\nNewline 4..4\nEndOfFile 4..4\n"
        );
    }

    #[test]
    fn a_backslash_before_a_blank_or_comment_line_keeps_the_logical_line() {
        assert_eq!(
            lex("x = 1 \\\n\n"),
            "Name 0..1\nEqual 2..3\nNumber 4..5\nNewline 8..9\nEndOfFile 9..9\n"
        );
        assert_eq!(
            lex("x = 1 \\\n# c\n"),
            "Name 0..1\nEqual 2..3\nNumber 4..5\nComment 8..11\nNewline 11..12\nEndOfFile 12..12\n"
        );
        assert_eq!(
            lex("x\n\\\n\n"),
            "Name 0..1\nNewline 1..2\nNonLogicalNewline 4..5\nEndOfFile 5..5\n"
        );
    }

    #[test]
    fn a_backslash_joins_lines_inside_leading_whitespace() {
        assert_eq!(
            lex("if 1:\n  \\\n  x\n"),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nIndent 10..12\nName 12..13\nNewline 13..14\nDedent 14..14\nEndOfFile 14..14\n"
        );
        assert_eq!(
            lex("  \\\nx"),
            "Indent 4..4\nName 4..5\nNewline 5..5\nDedent 5..5\nEndOfFile 5..5\n"
        );
    }

    #[test]
    fn the_first_backslash_in_leading_whitespace_sets_both_columns() {
        assert_eq!(
            lex("if 1:\n \\\n    x\n"),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nIndent 9..13\nName 13..14\nNewline 14..15\nDedent 15..15\nEndOfFile 15..15\n"
        );
        assert_eq!(lex("if 1:\n\t\\\n x\n\ty\n"), "InconsistentTabs 13\n");
    }

    #[test]
    fn a_backslash_followed_by_anything_else_is_an_error() {
        assert_eq!(lex("x \\ y"), "UnexpectedByte 2\n");
        assert_eq!(lex("x\\# c\n"), "UnexpectedByte 1\n");
        assert_eq!(lex("if 1:\n  \\ x\n"), "UnexpectedByte 8\n");
    }

    #[test]
    fn a_backslash_at_the_end_of_input_is_an_error() {
        assert_eq!(lex("x\\"), "UnexpectedByte 1\n");
        assert_eq!(lex("x\\\n"), "UnexpectedByte 1\n");
        assert_eq!(lex("\\\n"), "UnexpectedByte 0\n");
        assert_eq!(lex("x = (1,\\\r\n"), "UnexpectedByte 7\n");
    }

    #[test]
    fn a_backslash_before_crlf_or_a_lone_carriage_return_joins_lines() {
        assert_eq!(
            lex("x\\\r\ny"),
            "Name 0..1\nName 4..5\nNewline 5..5\nEndOfFile 5..5\n"
        );
        assert_eq!(
            lex("x\\\ry"),
            "Name 0..1\nName 3..4\nNewline 4..4\nEndOfFile 4..4\n"
        );
    }

    #[test]
    fn a_backslash_joins_lines_inside_an_fstring_field() {
        assert_eq!(
            lex("f\"{x\\\n}\""),
            "FstringStart 0..2\nLbrace 2..3\nName 3..4\nRbrace 6..7\nFstringEnd 7..8\nNewline 8..8\nEndOfFile 8..8\n"
        );
    }

    fn indented(levels: usize) -> String {
        let mut source = String::new();
        let mut level = 0;
        while level < levels {
            source.push_str(&" ".repeat(level));
            source.push_str("if a:\n");
            level += 1;
        }
        source.push_str(&" ".repeat(levels));
        source.push_str("b\n");
        source
    }

    #[test]
    fn at_most_99_indentation_levels() {
        let deepest = indented(99);
        let end = deepest.len();
        assert!(lex(&deepest).ends_with(&format!("Dedent {end}..{end}\nEndOfFile {end}..{end}\n")));
        let too_deep = indented(100);
        let offset = too_deep.len() - 2;
        assert_eq!(lex(&too_deep), format!("TooManyIndentLevels {offset}\n"));
    }

    #[test]
    fn at_most_200_open_brackets() {
        assert!(!lex(&format!("{}{}", "(".repeat(200), ")".repeat(200))).starts_with("TooMany"));
        assert_eq!(
            lex(&format!("{}{}", "(".repeat(201), ")".repeat(201))),
            "TooManyNestedBrackets 200\n"
        );
        assert_eq!(
            lex(&format!("{}f'{{(x)}}'{}", "(".repeat(199), ")".repeat(199))),
            "TooManyNestedBrackets 202\n"
        );
    }

    #[test]
    fn a_closing_bracket_must_match_the_last_open_one() {
        assert_eq!(lex("(]"), "UnmatchedBracket 1\n");
        assert_eq!(lex("[(1])"), "UnmatchedBracket 3\n");
        assert_eq!(lex("{1: (2})"), "UnmatchedBracket 6\n");
        assert_eq!(lex("f'{[a)}'"), "UnmatchedBracket 5\n");
    }

    #[test]
    fn a_last_line_with_only_a_comment_gets_a_non_logical_newline() {
        assert_eq!(
            lex("# c"),
            "Comment 0..3\nNonLogicalNewline 3..3\nEndOfFile 3..3\n"
        );
        assert_eq!(
            lex("x\n  # c"),
            "Name 0..1\nNewline 1..2\nComment 4..7\nNonLogicalNewline 7..7\nEndOfFile 7..7\n"
        );
    }

    #[test]
    fn a_last_line_with_only_whitespace_gets_a_non_logical_newline() {
        assert_eq!(
            lex("x\n  "),
            "Name 0..1\nNewline 1..2\nNonLogicalNewline 4..4\nEndOfFile 4..4\n"
        );
        assert_eq!(
            lex("x\n\u{c}"),
            "Name 0..1\nNewline 1..2\nNonLogicalNewline 3..3\nEndOfFile 3..3\n"
        );
        assert_eq!(
            lex("if 1:\n    x\n  "),
            "KwIf 0..2\nNumber 3..4\nColon 4..5\nNewline 5..6\nIndent 6..10\nName 10..11\nNewline 11..12\nNonLogicalNewline 14..14\nDedent 14..14\nEndOfFile 14..14\n"
        );
    }
}
