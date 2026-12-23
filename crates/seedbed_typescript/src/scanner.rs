pub(crate) mod conflict;
pub(crate) mod decimal;
pub(crate) mod digits;
pub(crate) mod escape;
pub(crate) mod identifier;
mod jsdoc;
pub(crate) mod jsx;
pub(crate) mod keyword;
pub(crate) mod name;
pub(crate) mod number;
pub(crate) mod punctuator;
mod punctuators;
pub(crate) mod regexp;
mod run;
pub(crate) mod space;
pub(crate) mod string;
pub(crate) mod string_escape;
pub(crate) mod template;
pub(crate) mod trivia;
mod unicode;
pub(crate) mod utf8;
mod words;

use alloc::vec::Vec;

use self::keyword::lookup_word;
use self::name::{IdentifierName, read_name};
use self::run::{digit, name_start};
use self::trivia::scan_leading;
use crate::error::LexError;
use crate::source::{ByteStep, read_byte};
use crate::text::Span;
use crate::token::{Goal, Mode, Token, TokenFlags, TokenKind, Trivia};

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

type FlaggedLexeme = Result<(TokenKind, usize, TokenFlags), LexError>;

pub(crate) fn name_lead(byte: u8) -> bool {
    name_start(byte) || byte == b'#' || byte == b'\\' || byte >= 128
}

fn name_kind(id: &IdentifierName, hash: bool, jsx: bool) -> TokenKind {
    if hash {
        return if jsx {
            TokenKind::Identifier
        } else {
            TokenKind::PrivateIdentifier
        };
    }
    match lookup_word(id.info.key) {
        Some((kind, _)) => kind,
        None => TokenKind::Identifier,
    }
}

fn name_miss(bytes: &[u8], pos: usize, first: &ByteStep) -> LexError {
    if first.value == 0xef && run::match_pair(bytes, first.next, 0xbf, 0xbd).is_some() {
        LexError::NonTextFile
    } else {
        LexError::UnexpectedByte { offset: pos }
    }
}

fn name_lexeme(bytes: &[u8], pos: usize, first: &ByteStep, jsx: bool) -> FlaggedLexeme {
    let hash = first.value == b'#';
    let start = if hash { first.next } else { pos };
    let Some(id) = read_name(bytes, start, jsx)? else {
        return Err(name_miss(bytes, pos, first));
    };
    let kind = name_kind(&id, hash, jsx);
    let flags = TokenFlags {
        fixed: id.info.fixed,
        braced: id.info.braced,
    };
    Ok((kind, id.span.stop, flags))
}

pub(crate) fn string_lead(byte: u8) -> bool {
    byte == b'\'' || byte == b'"'
}

fn string_lexeme(bytes: &[u8], pos: usize) -> FlaggedLexeme {
    let Some(literal) = string::scan_string_literal(bytes, pos)? else {
        return Err(LexError::UnexpectedByte { offset: pos });
    };
    let flags = TokenFlags {
        fixed: literal.flags.fixed,
        braced: literal.flags.braced,
    };
    Ok((TokenKind::StringLiteral, literal.span.stop, flags))
}

pub(crate) fn template_lead(byte: u8, goal: Goal) -> bool {
    byte == b'`'
        || (byte == b'}'
            && matches!(
                goal,
                Goal::TemplateContinuation | Goal::TaggedTemplateContinuation
            ))
}

fn template_tagged(continuation: bool, goal: Goal) -> bool {
    if continuation {
        matches!(goal, Goal::TaggedTemplateContinuation)
    } else {
        !matches!(goal, Goal::TemplateStart)
    }
}

fn template_kind(continuation: bool, delimiter: template::TemplateDelimiter) -> TokenKind {
    match (continuation, delimiter) {
        (false, template::TemplateDelimiter::Backtick) => TokenKind::NoSubstitutionTemplateLiteral,
        (false, template::TemplateDelimiter::Substitution) => TokenKind::TemplateHead,
        (true, template::TemplateDelimiter::Substitution) => TokenKind::TemplateMiddle,
        (true, template::TemplateDelimiter::Backtick) => TokenKind::TemplateTail,
    }
}

fn template_lexeme(bytes: &[u8], pos: usize, continuation: bool, goal: Goal) -> FlaggedLexeme {
    let tagged = template_tagged(continuation, goal);
    let Some(literal) = template::scan_template_literal(bytes, pos, continuation, tagged)? else {
        return Err(LexError::UnexpectedByte { offset: pos });
    };
    let kind = template_kind(literal.continuation, literal.delimiter);
    let flags = TokenFlags {
        fixed: literal.flags.escapes.fixed,
        braced: literal.flags.escapes.braced,
    };
    Ok((kind, literal.span.stop, flags))
}

fn match_byte(bytes: &[u8], pos: usize, byte: u8) -> Option<usize> {
    match read_byte(bytes, pos) {
        Some(s) if s.value == byte => Some(s.next),
        Some(_) | None => None,
    }
}

type Lexeme = Result<(TokenKind, usize), LexError>;

pub(crate) fn number_lead(bytes: &[u8], first: &ByteStep) -> bool {
    if first.value == b'.' {
        return match read_byte(bytes, first.next) {
            Some(following) => digit(following.value),
            None => false,
        };
    }
    digit(first.value)
}

fn number_lexeme(bytes: &[u8], pos: usize) -> Lexeme {
    match number::scan_numeric_literal(bytes, pos) {
        Err(error) => Err(error),
        Ok(None) => Err(LexError::UnexpectedByte { offset: pos }),
        Ok(Some(n)) => {
            let kind = if n.bigint {
                TokenKind::BigIntLiteral
            } else {
                TokenKind::NumericLiteral
            };
            Ok((kind, n.stop))
        }
    }
}

fn regexp_lexeme(bytes: &[u8], pos: usize) -> Lexeme {
    match regexp::scan_regexp_literal(bytes, pos) {
        Err(error) => Err(error),
        Ok(None) => Err(LexError::UnexpectedByte { offset: pos }),
        Ok(Some(r)) => Ok((TokenKind::Regex, r.span.stop)),
    }
}

fn symbol(bytes: &[u8], pos: usize, first: &ByteStep, goal: Goal, mode: Mode) -> Lexeme {
    if first.value == b'/' && matches!(goal, Goal::Regex) {
        return regexp_lexeme(bytes, pos);
    }
    match punctuator::contextual_after(bytes, first, goal, mode) {
        Some(hit) => Ok(hit),
        None => Err(LexError::UnexpectedByte { offset: pos }),
    }
}

fn lexeme(bytes: &[u8], pos: usize, goal: Goal, mode: Mode) -> FlaggedLexeme {
    let plain = TokenFlags {
        fixed: false,
        braced: false,
    };
    let Some(first) = read_byte(bytes, pos) else {
        return Ok((TokenKind::Eof, pos, plain));
    };
    if name_lead(first.value) {
        return name_lexeme(bytes, pos, &first, matches!(goal, Goal::JsxTag));
    }
    if string_lead(first.value) {
        return string_lexeme(bytes, pos);
    }
    if template_lead(first.value, goal) {
        return template_lexeme(bytes, pos, first.value == b'}', goal);
    }
    let (kind, stop) = if number_lead(bytes, &first) {
        number_lexeme(bytes, pos)
    } else {
        symbol(bytes, pos, &first, goal, mode)
    }?;
    Ok((kind, stop, plain))
}

fn jsx_child_lexeme(bytes: &[u8], pos: usize) -> FlaggedLexeme {
    let plain = TokenFlags {
        fixed: false,
        braced: false,
    };
    if let Some((kind, stop)) = jsx::scan_jsx_delimiter(bytes, pos) {
        return Ok((kind, stop, plain));
    }
    let Some(text) = jsx::scan_jsx_text(bytes, pos)? else {
        return Ok((TokenKind::Eof, pos, plain));
    };
    let kind = if text.all_white_spaces {
        TokenKind::JsxTextAllWhiteSpaces
    } else {
        TokenKind::JsxText
    };
    Ok((kind, text.span.stop, plain))
}

fn goal_lexeme(bytes: &[u8], pos: usize, start: usize, goal: Goal, mode: Mode) -> FlaggedLexeme {
    if matches!(goal, Goal::JsxChild) {
        return jsx_child_lexeme(bytes, start);
    }
    if matches!(goal, Goal::JsdocNamepath) {
        return jsdoc::namepath_lexeme(bytes, start, mode);
    }
    if matches!(goal, Goal::JsxAttribute)
        && pos == start
        && let Some(span) = jsx::scan_jsx_attribute_string(bytes, start)?
    {
        let plain = TokenFlags {
            fixed: false,
            braced: false,
        };
        return Ok((TokenKind::StringLiteral, span.stop, plain));
    }
    lexeme(bytes, start, goal, mode)
}

fn scan_goal_leading(
    bytes: &[u8],
    pos: usize,
    goal: Goal,
) -> Result<(Vec<Trivia>, usize), LexError> {
    if matches!(goal, Goal::JsxChild) {
        return Ok((Vec::new(), pos));
    }
    scan_leading(bytes, pos)
}

pub fn scan(bytes: &[u8], pos: usize, goal: Goal, mode: Mode) -> Result<Token, LexError> {
    if bytes.len() < pos {
        return Err(LexError::InvalidPosition { offset: pos });
    }
    let (leading, start) = scan_goal_leading(bytes, pos, goal)?;
    let (kind, stop, flags) = goal_lexeme(bytes, pos, start, goal, mode)?;
    Ok(Token {
        kind,
        span: Span { start, stop },
        leading,
        goal,
        flags,
    })
}

#[cfg(test)]
mod tests {
    use core::mem::discriminant;

    use crate::Goal::{JsxAttribute, JsxChild, JsxTag, Normal, Regex, TypeDelimiter};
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
    fn module_namepaths_rescan_only_the_tail_of_a_module_keyword() {
        let goal = Goal::JsdocNamepath;
        let path = TokenKind::JsdocNamepath;
        for mode in [Ts, Tsx] {
            check(b"module:pkg.T,U", 0, Normal, mode, (TokenKind::KwModule, 6));
            check(b"module:pkg.T,U", 0, goal, mode, (path, 12));
            check(b"module /*x*/ ,U", 0, goal, mode, (path, 6));
            check(b"module 'a,b}'#foo,", 0, goal, mode, (path, 17));
            check(b"module\n* :pkg.T,", 0, goal, mode, (path, 15));
            check(b"module\n** :pkg.T,", 0, goal, mode, (path, 9));
            check(b"moduleX", 0, goal, mode, (TokenKind::Identifier, 7));
            check(b">>", 0, goal, mode, (TokenKind::RightShift, 2));
            let Ok(t) = scan(br" /*x*/ m\u006fdule:x\u{30},", 0, goal, mode) else {
                panic!("expected an escaped module path");
            };
            assert!(t.kind == path && t.flags.fixed && !t.flags.braced);
            assert_eq!((t.span.start, t.span.stop, t.leading.len()), (7, 26, 3));
            assert!(matches!(
                scan(br"module:x\u{30,", 0, goal, mode),
                Err(LexError::UnterminatedUnicodeEscape { offset: 13 })
            ));
        }
    }

    #[test]
    fn jsx_children_resume_at_the_byte_after_the_container() {
        let src = b"<A>{/*x*/} /*y*/</A>";
        check(src, 3, JsxChild, Tsx, (TokenKind::LeftBrace, 4));
        let Ok(close) = scan(src, 4, Normal, Tsx) else {
            panic!("expected closing brace after comment");
        };
        assert!(close.kind == TokenKind::RightBrace);
        assert_eq!((close.span.start, close.span.stop), (9, 10));
        assert_eq!(close.leading.len(), 1);
        assert!(matches!(
            close.leading[0].kind,
            TriviaKind::BlockComment { .. }
        ));
        check(
            src,
            close.span.stop,
            JsxChild,
            Tsx,
            (TokenKind::JsxText, 16),
        );
        check(src, 16, JsxChild, Tsx, (TokenKind::LessSlash, 18));
    }

    #[test]
    fn jsx_child_text_owns_whitespace_and_comment_spellings() {
        for mode in [Ts, Tsx] {
            check(b"<A> // </A>", 3, JsxChild, mode, (TokenKind::JsxText, 7));
            check(
                b"<A>\r\n {x}",
                3,
                JsxChild,
                mode,
                (TokenKind::JsxTextAllWhiteSpaces, 6),
            );
            check(b"</*", 0, JsxChild, mode, (TokenKind::LessSlash, 2));
            check(b"/*", 0, JsxChild, mode, (TokenKind::JsxText, 2));
            assert!(matches!(
                scan(b"<A> // }", 3, JsxChild, mode),
                Err(LexError::UnexpectedJsxRightBrace { offset: 7 })
            ));
        }
    }

    #[test]
    fn jsx_attribute_quotes_are_raw_only_without_leading_trivia() {
        for mode in [Ts, Tsx] {
            check(
                br"'\u{41}'",
                0,
                JsxAttribute,
                mode,
                (TokenKind::StringLiteral, 8),
            );
            check(
                br"<A p='\8'/>",
                5,
                JsxAttribute,
                mode,
                (TokenKind::StringLiteral, 9),
            );
            assert!(matches!(
                scan(br"<A p= '\8'/>", 5, JsxAttribute, mode),
                Err(LexError::NonOctalDecimalEscape { offset: 7 })
            ));
            let Ok(item) = scan(b"/*\n*/'\\u0041\\u{42}'", 0, JsxAttribute, mode) else {
                panic!("expected ordinary string after trivia");
            };
            assert!(item.kind == TokenKind::StringLiteral);
            assert_eq!((item.span.start, item.span.stop), (5, 19));
            assert!(item.flags.fixed && item.flags.braced);
            assert!(item.preceding_line_break());
            check(b"{x}", 0, JsxAttribute, mode, (TokenKind::LeftBrace, 1));
            check(b">>", 0, JsxAttribute, mode, (TokenKind::Greater, 1));
        }
    }

    #[test]
    fn jsx_goals_distinguish_eof_from_an_invalid_offset() {
        for goal in [JsxChild, JsxAttribute] {
            check(b"x", 1, goal, Tsx, (TokenKind::Eof, 1));
            assert!(matches!(
                scan(b"x", 2, goal, Tsx),
                Err(LexError::InvalidPosition { offset: 2 })
            ));
        }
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
    fn regex_goal_rescans_the_slash_after_trivia() {
        let bytes = r"/*🍐*/ /=[/]\/b/π𐐀;".as_bytes();
        for (goal, kind, stop) in [
            (Normal, TokenKind::SlashAssign, 11),
            (Regex, TokenKind::Regex, bytes.len() - 1),
        ] {
            let Ok(token) = scan(bytes, 0, goal, Tsx) else {
                panic!("expected token after trivia");
            };
            assert!(token.kind == kind);
            assert_eq!((token.span.start, token.span.stop), (9, stop));
            assert_eq!(token.leading.len(), 2);
        }
        assert!(matches!(
            scan(b"/*x*/ /[/", 0, Regex, Ts),
            Err(LexError::UnterminatedRegex { offset: 6 })
        ));
    }

    #[test]
    fn regex_class_ends_at_the_first_unescaped_closing_bracket() {
        let bytes = b"/[[a]/b]/v";
        check(bytes, 0, Regex, Ts, (TokenKind::Regex, 7));
        check(bytes, 7, Normal, Ts, (TokenKind::RightBracket, 8));
    }

    #[test]
    fn punctuation_splits_leave_the_suffix_available_for_a_fresh_scan() {
        for mode in [Ts, Tsx] {
            check(b"@", 0, Normal, mode, (TokenKind::At, 1));
            check(b"....5", 0, Normal, mode, (TokenKind::Ellipsis, 3));
            check(b"....5", 3, Normal, mode, (TokenKind::NumericLiteral, 5));
            check(b"?.3", 0, Normal, mode, (TokenKind::Question, 1));
            check(b"?.3", 1, Normal, mode, (TokenKind::NumericLiteral, 3));
            check(b"?.x", 0, Normal, mode, (TokenKind::QuestionDot, 2));
            check(b"/=x/", 0, Normal, mode, (TokenKind::SlashAssign, 2));
            check(b"/=x/", 0, Regex, mode, (TokenKind::Regex, 4));
            check(
                b">>>=",
                0,
                Normal,
                mode,
                (TokenKind::UnsignedRightShiftAssign, 4),
            );
            check(b">>>=", 0, TypeDelimiter, mode, (TokenKind::Greater, 1));
            check(b">>>=", 1, Normal, mode, (TokenKind::RightShiftAssign, 4));
            check(b"*=>", 0, TypeDelimiter, mode, (TokenKind::Star, 1));
            check(b"*=>", 1, Normal, mode, (TokenKind::Arrow, 3));
            check(b"???=", 0, TypeDelimiter, mode, (TokenKind::Question, 1));
            check(
                b"???=",
                1,
                TypeDelimiter,
                mode,
                (TokenKind::NullishAssign, 4),
            );
        }
    }

    #[test]
    fn keyword_lookup_uses_the_entire_name() {
        check(b"const", 0, Normal, Ts, (TokenKind::KwConst, 5));
        check(b"if(", 0, Normal, Ts, (TokenKind::KwIf, 2));
        check(b"number", 0, Normal, Ts, (TokenKind::KwNumber, 6));
        for word in [&b"const$"[..], b"if2", b"number_"] {
            check(word, 0, Normal, Ts, (TokenKind::Identifier, word.len()));
        }
    }

    #[test]
    fn numbers_distinguish_a_fraction_from_a_property_dot() {
        check(b"109;", 0, Normal, Ts, (TokenKind::NumericLiteral, 3));
        check(b"x=.5", 2, Normal, Tsx, (TokenKind::NumericLiteral, 4));
        check(b"1..f()", 0, Normal, Ts, (TokenKind::NumericLiteral, 2));
        check(b"1..f()", 2, Normal, Ts, (TokenKind::Dot, 3));
        check(b"1.e+2", 0, Regex, Ts, (TokenKind::NumericLiteral, 5));
        check(
            b"1_0n;",
            0,
            TypeDelimiter,
            Ts,
            (TokenKind::BigIntLiteral, 4),
        );
        check(b"0xAB_CDn", 0, JsxTag, Tsx, (TokenKind::BigIntLiteral, 8));
    }

    #[test]
    fn strings_keep_line_breaks_inside_the_token_out_of_leading_trivia() {
        let src = "x; '\\uD800\\\r\n🍐\\u{10ffff}';";
        for goal in [Normal, Regex, TypeDelimiter, JsxTag] {
            let Ok(token) = scan(src.as_bytes(), 2, goal, Tsx) else {
                panic!("expected string token");
            };
            assert!(matches!(token.kind, TokenKind::StringLiteral));
            assert_eq!((token.span.start, token.span.stop), (3, src.len() - 1));
            assert!(token.flags.fixed && token.flags.braced);
            assert!(!token.preceding_line_break());
        }
        check(b"\"\0\";", 0, Normal, Ts, (TokenKind::StringLiteral, 3));
        assert!(matches!(
            scan(b" '\xED\xA0\x80'", 0, Normal, Ts),
            Err(LexError::InvalidUtf8 { offset: 2 })
        ));
    }

    #[test]
    fn keyword_lookup_preserves_both_escape_forms_and_intervening_letters() {
        for (src, kind, fixed, braced) in [
            (r"\u0061\u{73}", TokenKind::KwAs, true, true),
            (r"\u0069z\u{66}", TokenKind::Identifier, true, true),
            (r"\u{69}f", TokenKind::KwIf, false, true),
            (r"#\u0069f", TokenKind::PrivateIdentifier, true, false),
        ] {
            let Ok(token) = scan(src.as_bytes(), 0, Normal, Ts) else {
                panic!("expected name in {src}");
            };
            assert!(token.kind == kind);
            assert_eq!((token.span.start, token.span.stop), (0, src.len()));
            assert_eq!((token.flags.fixed, token.flags.braced), (fixed, braced));
        }
    }

    #[test]
    fn hash_names_follow_the_goal_and_report_the_first_invalid_byte() {
        check(b"#if-x", 0, Normal, Tsx, (TokenKind::PrivateIdentifier, 3));
        check(b"#if-x", 0, JsxTag, Tsx, (TokenKind::Identifier, 5));
        assert!(matches!(
            scan(b" #1", 0, JsxTag, Tsx),
            Err(LexError::UnexpectedByte { offset: 1 })
        ));
        assert!(matches!(
            scan(b"#a\xff", 0, Normal, Ts),
            Err(LexError::InvalidUtf8 { offset: 2 })
        ));
    }

    #[test]
    fn replacement_character_marks_a_non_text_file_only_at_token_start() {
        let src = b"#x\xef\xbf\xbd";
        check(src, 0, Normal, Ts, (TokenKind::PrivateIdentifier, 2));
        assert!(matches!(
            scan(src, 2, Normal, Ts),
            Err(LexError::NonTextFile)
        ));
        check(src, 2, JsxChild, Tsx, (TokenKind::JsxText, 5));
        for src in [" #\u{fffd}", " \u{fffc}", r" \uFFFD"] {
            assert!(matches!(
                scan(src.as_bytes(), 0, Normal, Ts),
                Err(LexError::UnexpectedByte { offset: 1 })
            ));
        }
        for src in [&b" \xef\xbf"[..], b" \xef\xbf\xff"] {
            assert!(matches!(
                scan(src, 0, Normal, Ts),
                Err(LexError::InvalidUtf8 { offset: 1 })
            ));
        }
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
            Err(LexError::IdentifierAfterNumber { offset: 2 })
        ));
        assert!(matches!(
            scan(b" 00", 0, Normal, Ts),
            Err(LexError::LegacyOctal { offset: 1 })
        ));
        assert!(matches!(
            scan(b"x= .5e+", 2, Normal, Tsx),
            Err(LexError::DigitExpected { offset: 7 })
        ));
        assert!(matches!(
            scan(b" 1.0n", 0, Normal, Ts),
            Err(LexError::BigintFraction { offset: 1 })
        ));
    }
}
