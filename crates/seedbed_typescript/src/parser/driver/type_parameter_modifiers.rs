use super::arrow_probe::name;
use crate::error::ParseError;
use crate::parser::full::{Context, Items, Parser, Request};
use crate::parser::modifier_list::read_modifier_list;
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, TokenKind};

fn lead(context: Context, kind: TokenKind) -> bool {
    kind == TokenKind::KwIn || kind == TokenKind::KwConst || name(context, kind)
}

pub(super) fn read(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
) -> Result<(Option<Items>, usize), ParseError> {
    let first = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if !lead(q.context, first.kind) {
        return Ok((None, q.pos));
    }
    let child = Request {
        context: Context {
            permit_const_modifier: true,
            ..q.context
        },
        ..q
    };
    let items = match read_modifier_list(src, state, child) {
        Ok(items) => items,
        Err(ParseError::Miss) => return Ok((None, q.pos)),
        Err(e) => return Err(e),
    };
    let pos = items.span.stop;
    let next = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if name(q.context, next.kind) {
        Ok((Some(items), pos))
    } else {
        Err(ParseError::SyntaxError {
            offset: next.span.start,
        })
    }
}

#[cfg(test)]
pub(super) fn read_plain(
    src: &[u8],
    state: &mut Parser,
    q: Request,
) -> Result<(Option<Items>, usize), ParseError> {
    read(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        q,
    )
}

#[cfg(test)]
mod tests {
    use super::{Context, ParseError, Parser, Request, read_plain as read};
    use crate::{LexError, Mode, TokenKind};

    fn request(depth: usize) -> Request {
        Request {
            pos: 1,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn absence_keeps_the_cursor_and_the_committed_prefix() {
        let mut state = Parser::empty(Mode::Tsx);
        let Ok((Some(items), pos)) = read(b"< const in out T>", &mut state, request(2)) else {
            panic!("expected const and variance modifiers")
        };
        assert_eq!((items.span.start, items.span.stop, pos), (1, 14, 14));
        assert_eq!(items.values.len(), 3);
        assert!(state.log.token(2).unwrap().kind == TokenKind::KwOut);
        for (src, depth) in [
            ("<out>", 2),
            ("<const\nT>", 2),
            ("<export T>", 0),
            ("<>", 0),
        ] {
            assert!(matches!(
                read(src.as_bytes(), &mut state, request(depth)),
                Ok((None, 1))
            ));
            assert_eq!(state.log.checkpoint(), 3);
        }
    }

    #[test]
    fn lead_and_name_checks_use_the_outer_context() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            read(b"</*", &mut state, request(0)),
            Err(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 3
            }))
        ));
        assert!(matches!(
            read(b"<T>", &mut state, request(1)),
            Err(ParseError::Exhausted)
        ));
        let mut q = request(2);
        q.context.await_context = true;
        assert!(matches!(
            read(b"<in /* */ await>", &mut state, q),
            Err(ParseError::SyntaxError { offset: 10 })
        ));
        q.context.await_context = false;
        q.context.type_probe = true;
        assert!(matches!(
            read(br"<o\u0075t await>", &mut state, q),
            Ok((Some(_), 9))
        ));
    }
}
