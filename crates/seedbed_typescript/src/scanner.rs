pub(crate) mod conflict;
pub(crate) mod escape;
pub(crate) mod identifier;
pub(crate) mod keyword;
pub(crate) mod name;
mod run;
pub(crate) mod space;
pub(crate) mod trivia;
mod unicode;
pub(crate) mod utf8;
mod words;

use self::run::{Run, digit, name_start, scan_run};
use self::trivia::scan_leading;
use crate::error::LexError;
use crate::source::{ByteStep, read_byte};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenFlags, TokenKind};

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn scan_line_terminator_sequence(bytes: &[u8], pos: usize) -> Option<usize> {
    let Some(first) = read_byte(bytes, pos) else {
        return None;
    };
    if first.value == b'\n' {
        return Some(first.next);
    }
    if first.value == b'\r' {
        let Some(second) = read_byte(bytes, first.next) else {
            return Some(first.next);
        };
        return if second.value == b'\n' {
            Some(second.next)
        } else {
            Some(first.next)
        };
    }
    if first.value == 0xe2 {
        let Some(second) = read_byte(bytes, first.next) else {
            return None;
        };
        if second.value == 0x80 {
            let Some(third) = read_byte(bytes, second.next) else {
                return None;
            };
            if third.value == 0xa8 || third.value == 0xa9 {
                return Some(third.next);
            }
        }
    }
    None
}

fn word_is(bytes: &[u8], start: usize, stop: usize, word: &[u8]) -> bool {
    if stop - start != word.len() {
        return false;
    }
    let mut index = 0;
    while index < word.len() {
        if bytes[start + index] != word[index] {
            return false;
        }
        index += 1;
    }
    true
}

fn word_kind(bytes: &[u8], start: usize, stop: usize) -> TokenKind {
    if word_is(bytes, start, stop, b"const") {
        TokenKind::KwConst
    } else if word_is(bytes, start, stop, b"if") {
        TokenKind::KwIf
    } else if word_is(bytes, start, stop, b"number") {
        TokenKind::KwNumber
    } else {
        TokenKind::Identifier
    }
}

fn punctuation(byte: u8) -> Option<TokenKind> {
    Some(match byte {
        b'(' => TokenKind::LeftParen,
        b')' => TokenKind::RightParen,
        b'{' => TokenKind::LeftBrace,
        b'}' => TokenKind::RightBrace,
        b',' => TokenKind::Comma,
        b':' => TokenKind::Colon,
        b';' => TokenKind::Semicolon,
        b'.' => TokenKind::Dot,
        _ => return None,
    })
}

fn match_byte(bytes: &[u8], pos: usize, byte: u8) -> Option<usize> {
    match read_byte(bytes, pos) {
        Some(s) if s.value == byte => Some(s.next),
        Some(_) | None => None,
    }
}

type Lexeme = Result<(TokenKind, usize), LexError>;

fn decimal_integer(bytes: &[u8], pos: usize, first: &ByteStep) -> Lexeme {
    let stop = scan_run(bytes, first.next, Run::Digits);
    if first.value == b'0' && first.next < stop {
        return Err(LexError::LeadingZero { offset: pos });
    }
    if match_byte(bytes, stop, b'.').is_some() {
        return Err(LexError::UnexpectedByte { offset: stop });
    }
    Ok((TokenKind::Integer, stop))
}

fn simple_regex(bytes: &[u8], pos: usize, body: usize) -> Lexeme {
    let stop = scan_run(bytes, body, Run::RegexBody);
    let Some(last) = read_byte(bytes, stop) else {
        return Err(LexError::UnterminatedRegex { offset: pos });
    };
    if last.value == b'/' {
        return Ok((
            TokenKind::Regex,
            scan_run(bytes, last.next, Run::Name(false)),
        ));
    }
    if last.value == b'\\' || last.value == b'[' {
        return Err(LexError::UnexpectedByte { offset: stop });
    }
    Err(LexError::UnterminatedRegex { offset: pos })
}

fn symbol(bytes: &[u8], pos: usize, first: &ByteStep, goal: Goal, mode: Mode) -> Lexeme {
    if first.value == b'/' {
        if matches!(goal, Goal::Regex) {
            return simple_regex(bytes, pos, first.next);
        }
        return Ok((TokenKind::Slash, first.next));
    }
    if first.value == b'=' {
        return Ok(match match_byte(bytes, first.next, b'>') {
            Some(stop) => (TokenKind::Arrow, stop),
            None => (TokenKind::Equal, first.next),
        });
    }
    if first.value == b'>' {
        if matches!(goal, Goal::Normal)
            && let Some(stop) = match_byte(bytes, first.next, b'>')
        {
            return Ok((TokenKind::RightShift, stop));
        }
        return Ok((TokenKind::Greater, first.next));
    }
    if first.value == b'<' {
        if matches!(mode, Mode::Tsx)
            && let Some(stop) = match_byte(bytes, first.next, b'/')
            && match_byte(bytes, stop, b'*').is_none()
        {
            return Ok((TokenKind::LessSlash, stop));
        }
        return Ok((TokenKind::Less, first.next));
    }
    match punctuation(first.value) {
        Some(kind) => Ok((kind, first.next)),
        None => Err(LexError::UnexpectedByte { offset: pos }),
    }
}

fn lexeme(bytes: &[u8], pos: usize, goal: Goal, mode: Mode) -> Lexeme {
    let Some(first) = read_byte(bytes, pos) else {
        return Ok((TokenKind::Eof, pos));
    };
    if name_start(first.value) {
        let run = Run::Name(matches!(goal, Goal::JsxTag));
        let stop = scan_run(bytes, first.next, run);
        return Ok((word_kind(bytes, pos, stop), stop));
    }
    if digit(first.value) {
        return decimal_integer(bytes, pos, &first);
    }
    symbol(bytes, pos, &first, goal, mode)
}

pub fn scan(bytes: &[u8], pos: usize, goal: Goal, mode: Mode) -> Result<Token, LexError> {
    if bytes.len() < pos {
        return Err(LexError::InvalidPosition { offset: pos });
    }
    let (leading, start) = scan_leading(bytes, pos)?;
    let (kind, stop) = lexeme(bytes, start, goal, mode)?;
    Ok(Token {
        kind,
        span: Span { start, stop },
        leading,
        goal,
        flags: TokenFlags {
            fixed: false,
            braced: false,
        },
    })
}

#[cfg(test)]
mod tests {
    use core::mem::discriminant;

    use crate::Goal::{JsxTag, Normal, Regex, TypeDelimiter};
    use crate::Mode::{Ts, Tsx};
    use crate::{Goal, LexError, Mode, TokenKind, TriviaKind, scan, scan_line_terminator_sequence};

    #[test]
    fn longest_line_end_at_each_offset() {
        let bytes = "a\r\n\r\r\u{2028}\u{2029}\n".as_bytes();
        let ends = [
            None,
            Some(3),
            Some(3),
            Some(4),
            Some(5),
            Some(8),
            None,
            None,
            Some(11),
            None,
            None,
            Some(12),
            None,
        ];
        for (pos, expected) in ends.iter().enumerate() {
            assert_eq!(scan_line_terminator_sequence(bytes, pos), *expected);
        }
        assert_eq!(scan_line_terminator_sequence(bytes, usize::MAX), None);
    }

    #[test]
    fn incomplete_or_other_sequences_do_not_match() {
        for bytes in [
            &b"\xe2"[..],
            b"\xe2\x80",
            b"\xe2\x81\xa8",
            b"\xe2\x80\xaa",
            b"\0",
        ] {
            assert_eq!(scan_line_terminator_sequence(bytes, 0), None);
        }
    }

    fn check(bytes: &[u8], pos: usize, goal: Goal, mode: Mode, (kind, stop): (TokenKind, usize)) {
        let expected = discriminant(&goal);
        let Ok(token) = scan(bytes, pos, goal, mode) else {
            panic!("expected token at {pos} in {bytes:?}");
        };
        assert_eq!(discriminant(&token.goal), expected);
        assert_eq!(discriminant(&token.kind), discriminant(&kind));
        assert_eq!((token.span.start, token.span.stop), (pos, stop));
        assert!(token.leading.is_empty());
        assert!(!token.flags.fixed && !token.flags.braced);
    }

    #[test]
    fn goal_and_mode_select_the_token_boundary() {
        check(b"/x/g", 0, Normal, Ts, (TokenKind::Slash, 1));
        check(b"/x/g", 0, Regex, Ts, (TokenKind::Regex, 4));
        check(b"T>>", 1, Normal, Ts, (TokenKind::RightShift, 3));
        check(b"T>>", 1, TypeDelimiter, Ts, (TokenKind::Greater, 2));
        check(b"<a-b/>", 1, Normal, Tsx, (TokenKind::Identifier, 2));
        check(b"<a-b/>", 1, JsxTag, Tsx, (TokenKind::Identifier, 4));
        check(b"<//x\nT>", 0, TypeDelimiter, Ts, (TokenKind::Less, 1));
        check(
            b"<//x\nT>",
            0,
            TypeDelimiter,
            Tsx,
            (TokenKind::LessSlash, 2),
        );
        check(b"</*x*/T>", 0, TypeDelimiter, Tsx, (TokenKind::Less, 1));
    }

    #[test]
    fn keyword_lookup_uses_the_entire_name() {
        check(b"const", 0, Normal, Ts, (TokenKind::KwConst, 5));
        check(b"if(", 0, Normal, Ts, (TokenKind::KwIf, 2));
        check(b"number", 0, Normal, Ts, (TokenKind::KwNumber, 6));
        for word in [&b"const$"[..], b"if2", b"number_"] {
            check(word, 0, Normal, Ts, (TokenKind::Identifier, word.len()));
        }
        check(b"109;", 0, Normal, Ts, (TokenKind::Integer, 3));
    }

    #[test]
    fn eof_owns_trailing_trivia() {
        let Ok(token) = scan(b"x \t//y\n", 1, Normal, Ts) else {
            panic!("expected EOF");
        };
        assert!(matches!(token.kind, TokenKind::Eof));
        assert!(!token.flags.fixed && !token.flags.braced);
        assert_eq!((token.span.start, token.span.stop), (7, 7));
        assert_eq!(token.leading.len(), 3);
        assert!(matches!(token.leading[0].kind, TriviaKind::Space));
        assert!(matches!(token.leading[1].kind, TriviaKind::LineComment));
        assert!(matches!(token.leading[2].kind, TriviaKind::LineTerminator));
    }

    #[test]
    fn scanner_errors_keep_the_offending_offset() {
        assert!(matches!(
            scan(b"", usize::MAX, Normal, Ts),
            Err(LexError::InvalidPosition { offset: usize::MAX })
        ));
        assert!(matches!(
            scan(b"x= 08", 2, Normal, Tsx),
            Err(LexError::LeadingZero { offset: 3 })
        ));
        assert!(matches!(
            scan(b" /x\n/", 0, Regex, Ts),
            Err(LexError::UnterminatedRegex { offset: 1 })
        ));
        assert!(matches!(
            scan(b"1.f()", 0, Normal, Ts),
            Err(LexError::UnexpectedByte { offset: 1 })
        ));
    }
}
