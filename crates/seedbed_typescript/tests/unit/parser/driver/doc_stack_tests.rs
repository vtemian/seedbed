use super::{Input, probe_incremental, probe_incremental_input};
use crate::full::{Context, Parser, Request, StageError, Value};
use crate::{DelimitedRule, Mode, NodeRule, ParseError, Rule, TokenKind};

const TYPED: Rule = Rule::Node(NodeRule::JsdocParameterType);

fn request(pos: usize) -> Request {
    Request {
        pos,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn nested_typed_calls_keep_the_enclosing_entry() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let src = b"p\n* X";
        let input = Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let mut state = Parser::empty(mode);
        let q = request(1);
        let shallow = Request { depth: 1, ..q };
        assert!(matches!(
            probe_incremental_input(input, &mut state, shallow, TYPED),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(Value::Node(n)) = probe_incremental_input(input, &mut state, q, TYPED) else {
            panic!("expected an identifier type after the leading star")
        };
        assert_eq!((n.span.start, n.span.stop), (4, src.len()));
        assert_eq!(state.log.checkpoint(), 1);
        let token = state.log.token(0).unwrap();
        assert!(token.kind == TokenKind::Identifier && token.preceding_line_break());
    }
}

#[test]
fn variadic_operand_uses_the_position_before_the_dots_and_expands_once() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let src = b"p...\n* X\n* =";
        let mut state = Parser::empty(mode);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, request(0), name).is_ok());
        let Ok(Value::Node(n)) = probe_incremental(src, &mut state, request(1), TYPED) else {
            panic!("expected a variadic type with an optional marker")
        };
        assert_eq!((n.span.start, n.span.stop), (1, src.len()));
        let trace = [
            (TokenKind::Identifier, 0),
            (TokenKind::Ellipsis, 1),
            (TokenKind::Star, 5),
            (TokenKind::Identifier, 7),
            (TokenKind::Star, 9),
            (TokenKind::Equal, 11),
        ];
        assert_eq!(state.log.checkpoint(), trace.len());
        for (i, (kind, start)) in trace.into_iter().enumerate() {
            let item = state.log.token(i).unwrap();
            assert!(item.kind == kind);
            assert_eq!(item.span.start, start);
        }
    }
}

#[test]
fn optional_parameter_restores_the_parent_reader_before_the_close() {
    let list = Rule::Delimited(DelimitedRule::JsdocParameters);
    let src = b"(X=\n* )";
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut plain = Parser::empty(mode);
        assert!(matches!(
            probe_incremental(src, &mut plain, request(0), list),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
        let input = Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let mut active = Parser::empty(mode);
        let Ok(Value::Delimited(span, items)) =
            probe_incremental_input(input, &mut active, request(0), list)
        else {
            panic!("expected a list with an optional parameter")
        };
        assert_eq!(span.stop, src.len());
        assert_eq!(items.values.len(), 1);
        assert_eq!(active.log.checkpoint(), 4);
        let right = active.log.token(3).unwrap();
        assert!(right.kind == TokenKind::RightParen && right.preceding_line_break());
    }
}
