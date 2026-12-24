use seedbed_python::{TextRange, Token, TokenKind};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const OPENERS: [&[u8]; 3] = [b"\"\"\"{", b"\\\"\\\"\\\"{", b"'''{"];
const MESSAGE: &str = "user words interpolated inside raw triple quotes";

pub(crate) const INTERPOLATED_DOCSTRING: Rule = Rule {
    name: "interpolated-docstring",
    summary: "a string whose text puts a triple quote right before `{`",
    advice: "put user words in a helper that fences them",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let source = file.ast.source().as_bytes();
    let mut reported = 0;
    for token in file.ast.tokens().iter().filter(|token| is_string(token)) {
        for start in token.range.start..token.range.end {
            if !opens_at(source, start) {
                continue;
            }
            let line = file.place.lines.position(start).line;
            if line > reported {
                reported = line;
                let range = TextRange { start, end: start };
                found.push_range(&file.place, range, MESSAGE.to_owned());
            }
        }
    }
}

fn is_string(token: &Token) -> bool {
    matches!(
        token.kind,
        TokenKind::String
            | TokenKind::FstringStart
            | TokenKind::FstringMiddle
            | TokenKind::FstringEnd
            | TokenKind::TstringStart
            | TokenKind::TstringMiddle
            | TokenKind::TstringEnd
    )
}

fn opens_at(source: &[u8], start: usize) -> bool {
    let rest = source.get(start..).unwrap_or_default();
    OPENERS.iter().any(|opener| rest.starts_with(opener))
}
