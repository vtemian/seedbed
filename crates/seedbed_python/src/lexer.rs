mod cursor;
mod keywords;

use alloc::vec::Vec;

use crate::error::LexError;
use crate::text::TextRange;
use crate::token::{Token, TokenKind};
use cursor::{
    byte_at, is_digit, is_line_end, is_name_start, scan_comment, scan_digits, scan_name,
    scan_spaces,
};
use keywords::keyword;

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
        let end = scan_name(source, start + 1);
        return Ok(emit(state, keyword(source, start, end), end));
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
        first => {
            let second = byte_at(source, start + 1);
            let third = byte_at(source, start + 2);
            match operator(first, second, third) {
                Some((kind, width)) => Ok(emit(state, kind, start + width)),
                None => Err(LexError::UnexpectedByte { offset: start }),
            }
        }
    }
}

fn operator(first: u8, second: u8, third: u8) -> Option<(TokenKind, usize)> {
    match first {
        b':' => Some(with_equal(
            second,
            TokenKind::Colon,
            TokenKind::ColonEqual,
            1,
        )),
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
        b'!' => exclamation(second),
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

fn exclamation(second: u8) -> Option<(TokenKind, usize)> {
    if second == b'=' {
        Some((TokenKind::NotEqual, 2))
    } else {
        None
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

    fn kinds(source: &str) -> String {
        match tokenize(source.as_bytes()) {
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

    #[test]
    fn every_operator() {
        assert_eq!(
            kinds(
                "( ) [ ] { } : , ; + - * / | & < > = . % == != <= >= ~ ^ << >> ** += -= *= /= %= &= |= ^= <<= >>= **= // //= @ @= -> ... :="
            ),
            "Lpar Rpar Lsqb Rsqb Lbrace Rbrace Colon Comma Semi Plus Minus Star Slash Vbar Amper Less Greater Equal Dot Percent EqEqual NotEqual LessEqual GreaterEqual Tilde Circumflex LeftShift RightShift DoubleStar PlusEqual MinEqual StarEqual SlashEqual PercentEqual AmperEqual VbarEqual CircumflexEqual LeftShiftEqual RightShiftEqual DoubleStarEqual DoubleSlash DoubleSlashEqual At AtEqual Rarrow Ellipsis ColonEqual Newline EndOfFile"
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
}
