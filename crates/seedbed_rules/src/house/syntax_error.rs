use seedbed_python::{LexError, ParseError, TextRange};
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
        SyntaxError::Lex(LexError::UnexpectedByte { offset }) => unexpected(source, *offset),
        SyntaxError::Lex(error) => lexical(*error).to_owned(),
        SyntaxError::Parse(ParseError::InvalidSyntax { .. }) => "invalid syntax".to_owned(),
        SyntaxError::Parse(ParseError::TooDeep { .. }) => "nested too deeply to parse".to_owned(),
        SyntaxError::Parse(ParseError::TooLarge) => "too large to parse".to_owned(),
    }
}

fn unexpected(source: &[u8], offset: usize) -> String {
    let rest = source.get(offset..).unwrap_or_default();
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

fn lexical(error: LexError) -> &'static str {
    match error {
        LexError::UnexpectedByte { .. } => "unexpected byte",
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
    }
}
