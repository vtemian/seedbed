use seedbed_python::{LexError, ParseError, TextRange, tokenize};
use seedbed_python_ast::SyntaxError;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::RefusedFile;

pub(crate) const SYNTAX_ERROR: Rule = Rule {
    name: "syntax-error",
    summary: "a file that cannot be parsed, which no other rule reads",
    advice: "fix the syntax, or exclude the file if it is not meant to be Python",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Refused(check),
};

fn check(file: &RefusedFile<'_>, found: &mut Diagnostics) {
    let offset = file.error.offset();
    let range = TextRange {
        start: offset,
        end: offset,
    };
    found.push_range(&file.place, range, message(file.source, file.error));
}

fn message(source: &[u8], error: &SyntaxError) -> String {
    match error {
        SyntaxError::Lex(error) => lexical(source, *error),
        SyntaxError::Parse(ParseError::InvalidSyntax { .. }) => "invalid syntax".to_owned(),
        SyntaxError::Parse(ParseError::TooDeep { .. }) => "nested too deeply to parse".to_owned(),
        SyntaxError::Parse(ParseError::TooLarge) => "too large to parse".to_owned(),
    }
}

fn lexical(source: &[u8], error: LexError) -> String {
    let message = match error {
        LexError::UnexpectedByte { offset } => return unexpected(source, offset),
        LexError::NullByte { .. } => "null byte",
        LexError::UnsupportedEncoding { .. } => "declares an encoding other than UTF-8",
        LexError::InconsistentTabs { .. } => {
            "inconsistent use of tabs and spaces in the indentation"
        }
        LexError::TooManyIndentLevels { .. } => "too many indentation levels",
        LexError::IndentTooWide { .. } => "the indentation is too wide",
        LexError::InconsistentDedent { .. } => "the indentation matches no enclosing block",
        LexError::UnmatchedBracket { .. } => "closing bracket without an opening one",
        LexError::UnclosedBracket { .. } => "the file ends inside an open bracket",
        LexError::TooManyNestedBrackets { .. } => "too many nested brackets",
        LexError::TooManyNestedStrings { .. } => "too many nested f-strings or t-strings",
        LexError::TooManyNestedFields { .. } => "too many nested replacement fields",
    };
    message.to_owned()
}

fn unexpected(source: &[u8], offset: usize) -> String {
    let rest = source.get(offset..).unwrap_or_default();
    let known = match rest.first() {
        Some(b'\'' | b'"') => unterminated(source, offset),
        Some(b'\\') => Some(continuation(rest)),
        Some(_) | None => bad_number(source, offset),
    };
    known.map_or_else(|| unexpected_character(rest), str::to_owned)
}

fn unterminated(source: &[u8], offset: usize) -> Option<&'static str> {
    if closes_in_format_spec(source, offset) {
        return None;
    }
    match source.get(offset..).unwrap_or_default() {
        [b'\'', b'\'', b'\'', ..] | [b'"', b'"', b'"', ..] => {
            Some("unterminated triple-quoted string literal")
        }
        [..] => Some("unterminated string literal"),
    }
}

fn closes_in_format_spec(source: &[u8], offset: usize) -> bool {
    let mut probe = source.get(..offset).unwrap_or_default().to_vec();
    probe.push(b'\n');
    matches!(
        tokenize(&probe),
        Err(LexError::UnexpectedByte { offset: at }) if at == offset
    )
}

fn continuation(rest: &[u8]) -> &'static str {
    match rest {
        [_] | [_, b'\n' | b'\r'] | [_, b'\r', b'\n'] => {
            "unexpected end of file after a line continuation"
        }
        [..] => "unexpected character after a line continuation",
    }
}

fn bad_number(source: &[u8], offset: usize) -> Option<&'static str> {
    let rest = source.get(offset..).unwrap_or_default();
    let cut_short = match number_before(source, offset) {
        Some(number) => rest.first().is_some_and(|byte| is_word(*byte)) || lacks_digits(number),
        None => return leading_zero(rest),
    };
    cut_short.then_some("invalid number literal")
}

fn leading_zero(rest: &[u8]) -> Option<&'static str> {
    matches!(rest, [b'0', b'0'..=b'9' | b'_', ..])
        .then_some("leading zeros are not permitted in a decimal integer")
}

fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn number_before(source: &[u8], offset: usize) -> Option<&[u8]> {
    let before = source.get(..offset)?;
    let mut start = before.len();
    while start > 0 && continues_number(before.split_at(start).0) {
        start -= 1;
    }
    let word = before.get(start..)?;
    matches!(word, [b'0'..=b'9', ..] | [b'.', b'0'..=b'9', ..]).then_some(word)
}

fn continues_number(before: &[u8]) -> bool {
    match before {
        [.., b'0'..=b'9' | b'.', b'e' | b'E', b'+' | b'-'] => true,
        [.., byte] => is_word(*byte) || *byte == b'.',
        [] => false,
    }
}

fn lacks_digits(number: &[u8]) -> bool {
    match number {
        [b'0', b'x' | b'X' | b'o' | b'O' | b'b' | b'B']
        | [b'0', b'x' | b'X' | b'o' | b'O' | b'b' | b'B', b'_'] => true,
        [b'0', b'x' | b'X', ..] => false,
        [.., b'e' | b'E', b'+' | b'-'] => true,
        [..] => false,
    }
}

fn unexpected_character(rest: &[u8]) -> String {
    let character = rest
        .utf8_chunks()
        .next()
        .and_then(|chunk| chunk.valid().chars().next());
    match (character, rest.first()) {
        (Some(character), _) if character.is_ascii_graphic() => {
            format!("unexpected character `{character}`")
        }
        (Some(character), _) => {
            format!("unexpected character U+{:04X}", u32::from(character))
        }
        (None, Some(byte)) => format!("not UTF-8: unexpected byte 0x{byte:02X}"),
        (None, None) => "unexpected end of file".to_owned(),
    }
}
