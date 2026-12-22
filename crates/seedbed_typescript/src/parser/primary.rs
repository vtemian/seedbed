use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Kind, Node, Parsed, Parser, Request};
use crate::scanner::scan;
use crate::token::{Goal, Token, TokenKind};

pub(super) fn record(
    state: &mut Parser,
    context: Context,
    item: Token,
    kind: Kind,
) -> Result<Parsed, ParseError> {
    let span = item.span;
    state.log.push(item)?;
    state.push(Node {
        span,
        context,
        kind,
    })
}

fn permits_reference(ctx: Context, kind: TokenKind) -> bool {
    !(ctx.await_context && kind == TokenKind::KwAwait
        || ctx.yield_context && kind == TokenKind::KwYield)
}

fn name(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    role: NameRole,
    reference: bool,
) -> Result<Parsed, ParseError> {
    if request.depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let item = match scan(src, request.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !role.accepts(item.kind) {
        return Err(ParseError::Miss);
    }
    if reference && !permits_reference(request.context, item.kind) {
        return Err(ParseError::Miss);
    }
    record(state, request.context, item, Kind::Identifier)
}

pub fn parse_binding_identifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Ordinary, false)
}

pub fn parse_property_identifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Property, false)
}

pub fn parse_identifier_reference(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Ordinary, true)
}

pub fn parse_label_identifier(
    src: &[u8],
    state: &mut Parser,
    request: Request,
) -> Result<Parsed, ParseError> {
    name(src, state, request, NameRole::Ordinary, true)
}

#[cfg(test)]
mod tests {
    use super::{
        parse_binding_identifier, parse_identifier_reference, parse_label_identifier,
        parse_property_identifier,
    };
    use crate::full::{Context, Parser, Request};
    use crate::{LexError, Mode, ParseError, TokenKind};

    #[test]
    fn context_restrictions_leave_the_live_prefix_intact() {
        let src = b"x /* t */ aw\\u0061it yield class";
        let ctx = Context {
            yield_context: true,
            await_context: true,
            ..Context::root()
        };
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut req = Request {
                pos: 0,
                depth: 1,
                context: ctx,
            };
            let Ok(x) = parse_identifier_reference(src, &mut state, req) else {
                panic!("expected an ordinary identifier")
            };
            req.pos = x.span.stop;
            assert!(matches!(
                parse_identifier_reference(src, &mut state, req),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let Ok(aw) = parse_binding_identifier(src, &mut state, req) else {
                panic!("expected a binding")
            };
            let token = state.log.token(1).unwrap();
            assert!(matches!(token.kind, TokenKind::KwAwait) && token.flags.fixed);
            assert!(state.node(aw.id).unwrap().context.await_context);
            req.pos = aw.span.stop;
            assert!(matches!(
                parse_label_identifier(src, &mut state, req),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 2);
            req.context = Context::root();
            let Ok(label) = parse_label_identifier(src, &mut state, req) else {
                panic!("expected a label outside a generator")
            };
            req.pos = label.span.stop;
            assert!(matches!(
                parse_binding_identifier(src, &mut state, req),
                Err(ParseError::Miss)
            ));
            assert!(parse_property_identifier(src, &mut state, req).is_ok());
            assert_eq!(state.log.checkpoint(), 4);
        }
    }

    #[test]
    fn exhausted_calls_do_not_scan_or_commit_tokens() {
        let mut state = Parser::empty(Mode::Ts);
        let mut req = Request {
            pos: 1,
            depth: 0,
            context: Context::root(),
        };
        assert!(matches!(
            parse_binding_identifier(b"x/*", &mut state, req),
            Err(ParseError::Exhausted)
        ));
        req.depth = 1;
        assert!(matches!(
            parse_binding_identifier(b"x/*", &mut state, req),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 3
            }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}
