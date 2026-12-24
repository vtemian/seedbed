use alloc::vec::Vec;

use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::{Delimited, Parsed, Parser, Terminal, look_same_line};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use crate::tree::{Items, NodeId, NodeKind};

fn attached_arguments(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<(usize, Option<Items>), ParseError> {
    let opening = Terminal {
        goal: Goal::TypeDelimiter,
        kind: TokenKind::Less,
    };
    if !look_same_line(src, pos, state.mode, opening) {
        return Ok((pos, None));
    }
    match parse_type_arguments(src, state, pos, depth) {
        Ok(args) => Ok((args.span.stop, Some(args.items))),
        Err(ParseError::Miss) => Ok((pos, None)),
        Err(e) => Err(e),
    }
}

pub fn parse_type(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    match state.take(src, pos, Goal::Normal, TokenKind::KwNumber) {
        Ok(span) => return state.node(span, NodeKind::NumberKeyword),
        Err(ParseError::Miss) => {}
        Err(e) => return Err(e),
    }
    let name = state.ident_as(src, pos, NameRole::GenericType)?;
    let (stop, arguments) = attached_arguments(src, state, name.span.stop, depth - 1)?;
    let span = Span {
        start: name.span.start,
        stop,
    };
    state.node(
        span,
        NodeKind::TypeReference {
            name: name.id,
            arguments,
        },
    )
}

fn reserved_reference(src: &[u8], pos: usize, mode: Mode) -> bool {
    let Ok(item) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    NameRole::GenericType.accepts(item.kind) && !NameRole::Ordinary.accepts(item.kind)
}

fn type_argument(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if reserved_reference(src, pos, state.mode) {
        return Err(ParseError::Miss);
    }
    parse_type(src, state, pos, depth)
}

fn comma_type(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let comma = state.take(src, pos, Goal::Normal, TokenKind::Comma)?;
    type_argument(src, state, comma.stop, depth)
}

fn type_items(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Items, ParseError> {
    let mut values = Vec::new();
    let mut item = type_argument(src, state, pos, depth)?;
    loop {
        values.push(item.id);
        let stop = item.span.stop;
        let saved = state.log.checkpoint();
        match comma_type(src, state, stop, depth) {
            Ok(next) => item = next,
            Err(ParseError::Miss) => {
                state.log.rewind(saved);
                return Ok(Items {
                    span: Span { start: pos, stop },
                    values,
                    trailing_comma: false,
                });
            }
            Err(e) => return Err(e),
        }
    }
}

fn type_arguments_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    let left = state.take(src, pos, Goal::TypeDelimiter, TokenKind::Less)?;
    let items = type_items(src, state, left.stop, depth)?;
    let right = state.take(
        src,
        items.span.stop,
        Goal::TypeDelimiter,
        TokenKind::Greater,
    )?;
    Ok(Delimited {
        span: Span {
            start: left.start,
            stop: right.stop,
        },
        items,
    })
}

pub fn parse_type_arguments(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let saved = state.log.checkpoint();
    let result = type_arguments_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}

fn annotation_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    let colon = state.take(src, pos, Goal::Normal, TokenKind::Colon)?;
    parse_type(src, state, colon.stop, depth)
}

pub fn parse_annotation(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let saved = state.log.checkpoint();
    let result = annotation_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}

pub(super) fn optional_annotation(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<(usize, Option<NodeId>), ParseError> {
    match parse_annotation(src, state, pos, depth) {
        Ok(ty) => Ok((ty.span.stop, Some(ty.id))),
        Err(ParseError::Miss) => Ok((pos, None)),
        Err(e) => Err(e),
    }
}

fn parameter_list_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    let left = state.take(src, pos, Goal::Normal, TokenKind::LeftParen)?;
    let name = state.ident(src, left.stop)?;
    let (stop, annotation) = optional_annotation(src, state, name.span.stop, depth)?;
    let right = state.take(src, stop, Goal::Normal, TokenKind::RightParen)?;
    let span = Span {
        start: name.span.start,
        stop,
    };
    let param = state.node(
        span,
        NodeKind::Parameter {
            name: name.id,
            annotation,
        },
    )?;
    Ok(Delimited::single(left, right, stop, param.id, false))
}

pub fn parse_parameter_list(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let saved = state.log.checkpoint();
    let result = parameter_list_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}

pub fn parse_type_parameter(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Parsed, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let param = state.ident(src, pos)?;
    state.node(param.span, NodeKind::TypeParameter { name: param.id })
}

fn trailing_comma(src: &[u8], state: &mut Parser, pos: usize) -> Result<(usize, bool), ParseError> {
    match state.take(src, pos, Goal::Normal, TokenKind::Comma) {
        Ok(comma) => Ok((comma.stop, true)),
        Err(ParseError::Miss) => Ok((pos, false)),
        Err(e) => Err(e),
    }
}

fn type_parameters_body(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    let left = state.take(src, pos, Goal::TypeDelimiter, TokenKind::Less)?;
    let param = parse_type_parameter(src, state, left.stop, depth)?;
    let (stop, trailing_comma) = trailing_comma(src, state, param.span.stop)?;
    let right = state.take(src, stop, Goal::TypeDelimiter, TokenKind::Greater)?;
    Ok(Delimited::single(
        left,
        right,
        stop,
        param.id,
        trailing_comma,
    ))
}

pub fn parse_type_parameters(
    src: &[u8],
    state: &mut Parser,
    pos: usize,
    depth: usize,
) -> Result<Delimited, ParseError> {
    if depth == 0 {
        return Err(ParseError::Exhausted);
    }
    let saved = state.log.checkpoint();
    let result = type_parameters_body(src, state, pos, depth - 1);
    state.finish(saved, result)
}

#[cfg(test)]
mod tests {
    use super::{
        parse_annotation, parse_parameter_list, parse_type, parse_type_arguments,
        parse_type_parameters,
    };
    use crate::{
        Goal, LexError, Mode, NodeKind, ParseError, Parser, TokenKind, parse_type_parameter,
    };

    #[test]
    fn parameter_wraps_the_name_and_leaves_the_comma() {
        let src = b"< /*x*/T,>";
        let mut state = Parser::empty(Mode::Tsx);
        let result = parse_type_parameter(src, &mut state, 1, 1).ok().unwrap();
        assert_eq!((result.span.start, result.span.stop), (7, 8));
        let parent = state.arena.node(result.id).unwrap();
        let NodeKind::TypeParameter { name } = parent.kind else {
            panic!("expected a type parameter");
        };
        let child = state.arena.node(name).unwrap();
        assert!(matches!(child.kind, NodeKind::Identifier));
        assert_eq!((child.span.start, child.span.stop), (7, 8));
        assert_eq!(state.log.checkpoint(), 1);
        let token = state.log.token(0).unwrap();
        assert!(matches!(token.kind, TokenKind::Identifier));
        assert_eq!(token.leading.len(), 2);
        assert!(matches!(
            parse_type_parameter(src, &mut state, 8, 1),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn budget_is_checked_before_scanning() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_type_parameter(b"\0", &mut state, 0, 0),
            Err(ParseError::Exhausted)
        ));
        assert!(matches!(
            parse_type_parameter(b"\0", &mut state, 0, 1),
            Err(ParseError::Lexical(LexError::UnexpectedByte { offset: 0 }))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn list_spans_exclude_trailing_spaces_and_split_the_shift() {
        for mode in [Mode::Ts, Mode::Tsx] {
            for (src, comma, stop, count) in [
                (&b" < T >>"[..], false, 4, 3),
                (&b" < T , >>"[..], true, 6, 4),
            ] {
                let mut state = Parser::empty(mode);
                let list = parse_type_parameters(src, &mut state, 0, 2).ok().unwrap();
                assert_eq!((list.span.start, list.span.stop), (1, src.len() - 1));
                let items = list.items;
                assert_eq!((items.span.start, items.span.stop), (2, stop));
                assert_eq!(items.trailing_comma, comma);
                assert_eq!(items.values.len(), 1);
                let param = state.arena.node(items.values[0]).unwrap();
                assert!(matches!(param.kind, NodeKind::TypeParameter { .. }));
                assert_eq!((param.span.start, param.span.stop), (3, 4));
                assert_eq!(state.log.checkpoint(), count);
                let close = state.log.token(count - 1).unwrap();
                assert!(matches!(close.kind, TokenKind::Greater));
                assert!(matches!(close.goal, Goal::TypeDelimiter));
            }
        }
    }

    #[test]
    fn list_miss_restores_prior_tokens_and_keeps_prior_nodes() {
        for src in [&b"p<"[..], b"p<>", b"p<T", b"p<T,", b"p<T, U>"] {
            let mut state = Parser::empty(Mode::Ts);
            let prior = state.ident(src, 0).ok().unwrap();
            assert!(matches!(
                parse_type_parameters(src, &mut state, prior.span.stop, 2),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Identifier
            ));
            let node = state.arena.node(prior.id).unwrap();
            assert!(matches!(node.kind, NodeKind::Identifier));
            assert_eq!((node.span.start, node.span.stop), (0, 1));
        }
    }

    #[test]
    fn list_propagates_lexical_errors_and_exhaustion_without_rewinding() {
        for src in [&b"<\0"[..], b"<T\0", b"<T,\0"] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                parse_type_parameters(src, &mut state, 0, 2),
                Err(ParseError::Lexical(LexError::UnexpectedByte { offset })) if offset == src.len() - 1
            ));
            assert_eq!(state.log.checkpoint(), src.len() - 1);
        }
        for depth in [0, 1] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                parse_type_parameters(b"<\0", &mut state, 0, depth),
                Err(ParseError::Exhausted)
            ));
            assert_eq!(state.log.checkpoint(), depth);
        }
    }

    #[test]
    fn sibling_arguments_share_depth_and_nested_closers_are_separate() {
        let src = b"<A,B<C>>";
        assert!(matches!(
            parse_type_arguments(src, &mut Parser::empty(Mode::Ts), 0, 3),
            Err(ParseError::Exhausted)
        ));
        let mut state = Parser::empty(Mode::Ts);
        let args = parse_type_arguments(src, &mut state, 0, 4).ok().unwrap();
        assert_eq!((args.span.start, args.span.stop), (0, 8));
        assert_eq!((args.items.span.start, args.items.span.stop), (1, 7));
        assert!(!args.items.trailing_comma);
        assert_eq!(args.items.values.len(), 2);
        let a = state.arena.node(args.items.values[0]).unwrap();
        let b = state.arena.node(args.items.values[1]).unwrap();
        assert_eq!((a.span.start, a.span.stop), (1, 2));
        assert_eq!((b.span.start, b.span.stop), (3, 7));
        let NodeKind::TypeReference {
            arguments: Some(inner),
            ..
        } = &b.kind
        else {
            panic!("expected nested type arguments");
        };
        assert_eq!((inner.span.start, inner.span.stop), (5, 6));
        assert_eq!(inner.values.len(), 1);
        let c = state.arena.node(inner.values[0]).unwrap();
        assert_eq!((c.span.start, c.span.stop), (5, 6));
        assert_eq!(state.log.checkpoint(), 8);
        for i in [6, 7] {
            let close = state.log.token(i).unwrap();
            assert!(matches!(close.kind, TokenKind::Greater));
            assert!(matches!(close.goal, Goal::TypeDelimiter));
            assert_eq!((close.span.start, close.span.stop), (i, i + 1));
        }
    }

    #[test]
    fn number_precedes_references_and_arguments_require_the_same_line() {
        let mut state = Parser::empty(Mode::Tsx);
        let num = parse_type(b"number<B>", &mut state, 0, 1).ok().unwrap();
        assert_eq!(num.span.stop, 6);
        assert!(matches!(
            state.arena.node(num.id).unwrap().kind,
            NodeKind::NumberKeyword
        ));
        let mut state = Parser::empty(Mode::Tsx);
        let ty = parse_type(b"A/*x*/<B>=x", &mut state, 0, 3).ok().unwrap();
        assert_eq!(ty.span.stop, 9);
        assert_eq!(state.log.checkpoint(), 4);
    }

    #[test]
    fn failed_argument_lookahead_and_malformed_lists_leave_only_the_name() {
        for src in [&b"Pair/*\n*/<B>"[..], b"Pair<A,,B>", b"Pair\0", b"Pair/*"] {
            let mut state = Parser::empty(Mode::Ts);
            let ty = parse_type(src, &mut state, 0, 3).ok().unwrap();
            assert_eq!(ty.span.stop, 4);
            let node = state.arena.node(ty.id).unwrap();
            assert!(matches!(
                node.kind,
                NodeKind::TypeReference {
                    arguments: None,
                    ..
                }
            ));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Identifier
            ));
        }
    }

    #[test]
    fn lexical_errors_inside_arguments_propagate() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_type(b"Pair<A, \0>", &mut state, 0, 3),
            Err(ParseError::Lexical(LexError::UnexpectedByte { offset: 8 }))
        ));
    }

    #[test]
    fn parameter_list_distinguishes_the_name_from_the_optional_type() {
        for (src, depth, start, stop, count) in [
            (&b"( x )"[..], 2, 2, 3, 3),
            (b"(number: number)", 3, 1, 15, 5),
        ] {
            let mut short = Parser::empty(Mode::Tsx);
            assert!(matches!(
                parse_parameter_list(src, &mut short, 0, depth - 1),
                Err(ParseError::Exhausted)
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let list = parse_parameter_list(src, &mut state, 0, depth)
                .ok()
                .unwrap();
            assert_eq!((list.span.start, list.span.stop), (0, src.len()));
            let items = list.items;
            assert_eq!((items.span.start, items.span.stop), (1, stop));
            assert!(!items.trailing_comma);
            assert_eq!(items.values.len(), 1);
            let param = state.arena.node(items.values[0]).unwrap();
            assert_eq!((param.span.start, param.span.stop), (start, stop));
            let NodeKind::Parameter { name, annotation } = param.kind else {
                panic!("expected a parameter");
            };
            let id = state.arena.node(name).unwrap();
            assert!(matches!(id.kind, NodeKind::Identifier));
            assert_eq!(id.span.start, start);
            assert_eq!(annotation.is_some(), depth == 3);
            if let Some(ty) = annotation {
                let node = state.arena.node(ty).unwrap();
                assert!(matches!(node.kind, NodeKind::NumberKeyword));
                assert_eq!((id.span.stop, node.span.start, node.span.stop), (7, 9, 15));
            }
            assert_eq!(state.log.checkpoint(), count);
        }
    }

    #[test]
    fn parameter_and_annotation_misses_rewind_their_prefixes() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_annotation(b":", &mut state, 0, 2),
            Err(ParseError::Miss)
        ));
        assert_eq!(state.log.checkpoint(), 0);
        for src in [&b"(x:)"[..], b"(x:T", b"(x"] {
            assert!(matches!(
                parse_parameter_list(src, &mut state, 0, 3),
                Err(ParseError::Miss)
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn annotation_checks_depth_before_reading_the_type() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_annotation(b":\0", &mut state, 0, 1),
            Err(ParseError::Exhausted)
        ));
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            parse_annotation(b":\0", &mut state, 0, 2),
            Err(ParseError::Lexical(LexError::UnexpectedByte { offset: 1 }))
        ));
    }
}
