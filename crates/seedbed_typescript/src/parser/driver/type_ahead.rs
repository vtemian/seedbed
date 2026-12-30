use super::arrow_probe::name;
use super::yield_expression::expression_start;
use crate::error::LexError;
use crate::parser::full::Context;
use crate::parser::literal_type::read_number_ahead;
use crate::parser::reader::{Input, probe, scan};
use crate::scanner::trivia::scan_leading;
use crate::scanner::{name_lead, number_lead, string_lead, template_lead};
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

fn malformed_raw(src: &[u8], pos: usize, problem: LexError, grouped: bool) -> bool {
    let Ok((_, start)) = scan_leading(src, pos) else {
        return false;
    };
    let Some(first) = read_byte(src, start) else {
        return false;
    };
    malformed_lead(src, &first, problem, grouped)
}

pub(super) fn malformed(
    src: Input<'_, '_>,
    mode: Mode,
    pos: usize,
    problem: LexError,
    grouped: bool,
) -> bool {
    malformed_raw(src.src, probe(src, pos, mode), problem, grouped)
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

pub(super) fn starts(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    first: &Token,
    grouped: bool,
) -> bool {
    if lead(context, first.kind, grouped) {
        return true;
    }
    first.kind == TokenKind::Minus && read_number_ahead(src, first.span.stop, mode)
}

fn group(src: Input<'_, '_>, mode: Mode, context: Context, mut pos: usize) -> bool {
    loop {
        let first = match scan(src, pos, Goal::Normal, mode) {
            Ok(t) => t,
            Err(e) => return malformed(src, mode, pos, e, true),
        };
        if first.kind != TokenKind::LeftParen {
            return starts(src, mode, context, &first, true);
        }
        pos = first.span.stop;
    }
}

pub(super) fn ahead(src: Input<'_, '_>, mode: Mode, context: Context, first: &Token) -> bool {
    if first.kind == TokenKind::LeftParen {
        group(src, mode, context, first.span.stop)
    } else {
        starts(src, mode, context, first, false)
    }
}

pub(super) fn constraint_route(
    src: Input<'_, '_>,
    mode: Mode,
    context: Context,
    pos: usize,
) -> Result<Option<Token>, LexError> {
    let first = match scan(src, pos, Goal::Normal, mode) {
        Ok(t) => t,
        Err(e) => {
            if malformed(src, mode, pos, e, false) {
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
pub(super) fn constraint_route_plain(
    src: &[u8],
    mode: Mode,
    context: Context,
    pos: usize,
) -> Result<Option<Token>, LexError> {
    constraint_route(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        mode,
        context,
        pos,
    )
}

#[cfg(test)]
mod tests {
    use super::{
        Context, LexError, Mode, Token, TokenKind, constraint_route_plain as constraint_route,
    };
    use crate::parser::reader::Input;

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

    fn active(src: &[u8], mode: Mode, pos: usize) -> Result<Option<Token>, LexError> {
        super::constraint_route(
            Input {
                src,
                entry: Some(0),
                ahead: None,
                javascript: None,
            },
            mode,
            Context::root(),
            pos,
        )
    }

    #[test]
    fn typed_lookahead_skips_one_line_star_before_the_byte_probe() {
        let context = Context::root();
        for mode in [Mode::Ts, Mode::Tsx] {
            assert!(matches!(active(b"-\n * .5", mode, 0), Ok(None)));
            assert!(matches!(
                constraint_route(b"-\n * .5", mode, context, 0),
                Ok(Some(t)) if t.kind == TokenKind::Minus
            ));
            assert!(matches!(
                active(b"-\n * * .5", mode, 0),
                Ok(Some(t)) if t.kind == TokenKind::Minus
            ));
            assert!(matches!(active(b"x\n * 0x", mode, 1), Ok(None)));
            assert!(active(b"x\n * #1", mode, 1).is_err());
            assert!(matches!(active(b"(\n * #1", mode, 0), Ok(None)));
            assert!(matches!(
                active(b"(\n * /*", mode, 0),
                Ok(Some(t)) if t.kind == TokenKind::LeftParen
            ));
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
