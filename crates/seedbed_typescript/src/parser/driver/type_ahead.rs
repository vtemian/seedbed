use super::arrow_probe::name;
use super::yield_expression::expression_start;
use crate::error::LexError;
use crate::parser::full::Context;
use crate::parser::literal_type::number_ahead;
use crate::scanner::trivia::scan_leading;
use crate::scanner::{name_lead, number_lead, scan, string_lead, template_lead};
use crate::source::{ByteStep, read_byte};
use crate::token::{Goal, Mode, Token, TokenKind};

fn recognized(problem: LexError, byte: u8) -> bool {
    if matches!(problem, LexError::UnexpectedByte { .. }) {
        return byte == b'#';
    }
    !matches!(
        problem,
        LexError::InvalidPosition { .. } | LexError::InvalidUtf8 { .. } | LexError::NonTextFile
    )
}

fn malformed_lead(src: &[u8], first: &ByteStep, problem: LexError, grouped: bool) -> bool {
    if !recognized(problem, first.value) {
        return false;
    }
    if first.value == b'#' {
        return grouped;
    }
    name_lead(first.value)
        || string_lead(first.value)
        || template_lead(first.value, Goal::Normal)
        || number_lead(src, first)
}

pub(super) fn malformed(src: &[u8], pos: usize, problem: LexError, grouped: bool) -> bool {
    let Ok((_, start)) = scan_leading(src, pos) else {
        return false;
    };
    let Some(first) = read_byte(src, start) else {
        return false;
    };
    malformed_lead(src, &first, problem, grouped)
}

fn argument_lead(context: Context, kind: TokenKind) -> bool {
    if matches!(
        kind,
        TokenKind::KwVoid
            | TokenKind::KwNull
            | TokenKind::KwThis
            | TokenKind::KwTypeof
            | TokenKind::KwNew
            | TokenKind::KwTrue
            | TokenKind::KwFalse
            | TokenKind::KwImport
            | TokenKind::KwFunction
            | TokenKind::LeftBrace
            | TokenKind::LeftBracket
            | TokenKind::Less
            | TokenKind::Bar
            | TokenKind::Ampersand
            | TokenKind::StringLiteral
            | TokenKind::NumericLiteral
            | TokenKind::BigIntLiteral
            | TokenKind::Star
            | TokenKind::Question
            | TokenKind::Bang
            | TokenKind::Ellipsis
            | TokenKind::NoSubstitutionTemplateLiteral
            | TokenKind::TemplateHead
    ) {
        return true;
    }
    name(context, kind)
}

fn lead(context: Context, kind: TokenKind, grouped: bool) -> bool {
    if grouped
        && matches!(
            kind,
            TokenKind::RightParen
                | TokenKind::KwYield
                | TokenKind::KwAwait
                | TokenKind::PrivateIdentifier
                | TokenKind::At
                | TokenKind::KwConst
                | TokenKind::KwDefault
                | TokenKind::KwExport
                | TokenKind::KwIn
        )
    {
        return true;
    }
    argument_lead(context, kind)
}

pub(super) fn starts(src: &[u8], context: Context, first: &Token, grouped: bool) -> bool {
    if lead(context, first.kind, grouped) {
        return true;
    }
    first.kind == TokenKind::Minus && number_ahead(src, first.span.stop)
}

fn group(src: &[u8], mode: Mode, context: Context, mut pos: usize) -> bool {
    loop {
        let first = match scan(src, pos, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return malformed(src, pos, e, true),
        };
        if first.kind != TokenKind::LeftParen {
            return starts(src, context, &first, true);
        }
        pos = first.span.stop;
    }
}

pub(super) fn ahead(src: &[u8], mode: Mode, context: Context, first: &Token) -> bool {
    if first.kind == TokenKind::LeftParen {
        group(src, mode, context, first.span.stop)
    } else {
        starts(src, context, first, false)
    }
}

pub(super) fn constraint_route(
    src: &[u8],
    mode: Mode,
    context: Context,
    pos: usize,
) -> Result<Option<Token>, LexError> {
    let first = match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => {
            if malformed(src, pos, e, false) {
                return Ok(None);
            }
            return Err(e);
        }
    };
    if ahead(src, mode, context, &first) {
        return Ok(None);
    }
    if expression_start(src, mode, context.allow_in, &first) {
        Ok(Some(first))
    } else {
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::{Context, Mode, TokenKind, constraint_route};

    #[test]
    fn constraints_probe_groups_signs_and_malformed_tokens() {
        let context = Context::root();
        for src in [
            "T",
            "- /*x*/ .5",
            "-0x",
            "0x",
            "((#1",
            "(((const",
            "()",
            ";",
        ] {
            assert!(matches!(
                constraint_route(src.as_bytes(), Mode::Ts, context, 0),
                Ok(None)
            ));
        }
        for (src, kind) in [
            ("-x", TokenKind::Minus),
            ("((+x", TokenKind::LeftParen),
            ("(/*", TokenKind::LeftParen),
            ("#x", TokenKind::PrivateIdentifier),
        ] {
            assert!(matches!(
                constraint_route(src.as_bytes(), Mode::Tsx, context, 0),
                Ok(Some(t)) if t.kind == kind
            ));
        }
        for src in ["#1", "/*"] {
            assert!(constraint_route(src.as_bytes(), Mode::Ts, context, 0).is_err());
        }
    }

    #[test]
    fn restrictions_on_names_change_the_constraint_route() {
        let context = Context {
            await_context: true,
            ..Context::root()
        };
        assert!(matches!(
            constraint_route(b"await", Mode::Ts, context, 0),
            Ok(Some(t)) if t.kind == TokenKind::KwAwait
        ));
        assert!(matches!(
            constraint_route(b"((await", Mode::Ts, context, 0),
            Ok(None)
        ));
    }
}
