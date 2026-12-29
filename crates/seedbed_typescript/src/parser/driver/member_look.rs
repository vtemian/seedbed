use crate::parser::modifier::modifier_kind;
use crate::parser::named::property_word;
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Mode, Token, TokenKind};

fn direct(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::LeftParen | TokenKind::Less | TokenKind::KwGet | TokenKind::KwSet
    )
}

pub(super) fn literal(kind: TokenKind) -> bool {
    property_word(kind)
        || matches!(
            kind,
            TokenKind::StringLiteral | TokenKind::NumericLiteral | TokenKind::BigIntLiteral
        )
}

fn after(item: &Token) -> bool {
    matches!(
        item.kind,
        TokenKind::LeftParen
            | TokenKind::Less
            | TokenKind::Question
            | TokenKind::Colon
            | TokenKind::Comma
            | TokenKind::Semicolon
            | TokenKind::Eof
            | TokenKind::RightBrace
    ) || item.preceding_line_break()
}

fn last(src: Input<'_, '_>, mode: Mode, seen: bool, item: &Token) -> bool {
    if literal(item.kind) {
        match scan(src, item.span.stop, Goal::Normal, mode) {
            Ok(next) => after(&next),
            Err(_) => false,
        }
    } else {
        item.kind == TokenKind::LeftBracket || (seen && after(item))
    }
}

pub(super) fn ahead(src: Input<'_, '_>, mode: Mode, mut pos: usize) -> bool {
    let mut seen = false;
    loop {
        let Ok(item) = scan(src, pos, Goal::Normal, mode) else {
            return false;
        };
        if !seen && direct(item.kind) {
            return true;
        }
        if !modifier_kind(item.kind) {
            return last(src, mode, seen, &item);
        }
        seen = true;
        pos = item.span.stop;
    }
}

#[cfg(test)]
pub(super) fn ahead_plain(src: &[u8], mode: Mode, pos: usize) -> bool {
    ahead(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        mode,
        pos,
    )
}

#[cfg(test)]
mod tests {
    use super::ahead_plain as ahead;
    use crate::Mode;

    #[test]
    fn member_probe_honors_modifiers_name_forms_and_implicit_termination() {
        for src in [
            "(",
            "<T>",
            "get @",
            "set /*",
            "readonly static abstract key:",
            "readonly [x]",
            "static;",
            "[x]",
            "#x?",
            "13,",
            "123n }",
            "'x'\nY",
            "key",
            "key /*\n*/ other",
        ] {
            assert!(ahead(src.as_bytes(), Mode::Tsx, 0), "{src}");
        }
        for src in [
            "",
            "}",
            ";",
            ",",
            "/*",
            "name '",
            "name next",
            "static readonly @",
            "@a",
            "x /*",
            "a [k]",
            "x = 0",
        ] {
            assert!(!ahead(src.as_bytes(), Mode::Ts, 0), "{src}");
        }
        assert!(!ahead(b"()", Mode::Ts, usize::MAX));
    }
}
