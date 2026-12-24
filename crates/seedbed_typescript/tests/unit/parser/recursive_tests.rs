use crate::full::{Context, Kind, Parser, Request, StageError, Value, recursive};
use crate::{Mode, ParseError, TokenKind};

fn request() -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context::root(),
    }
}

#[test]
fn shared_file_entry_returns_only_raw_elements() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let Ok(Value::Items(items)) = recursive::parse_file(b"; }", &mut s, request()) else {
            panic!("expected the raw prefix before the closing brace")
        };
        assert_eq!(items.values.len(), 1);
        assert_eq!((items.span.start, items.span.stop), (0, 1));
        assert_eq!(s.log.checkpoint(), 1);
    }
}

#[test]
fn type_and_typed_jsdoc_are_callable_in_each_mode() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let mut s = Parser::empty(mode);
        let Ok(Value::Node(n)) = recursive::parse_type(b"string", &mut s, request()) else {
            panic!("expected a full primitive type")
        };
        assert!(matches!(
            s.node(n.id).unwrap().kind,
            Kind::KeywordType(TokenKind::KwString)
        ));
        let mut s = Parser::empty(mode);
        let src = b"...\n* X=";
        let Ok(Value::Node(n)) = recursive::parse_jsdoc_parameter_type(src, &mut s, request())
        else {
            panic!("expected an optional variadic type")
        };
        assert_eq!(n.span.stop, src.len());
        assert!(matches!(
            s.node(n.id).unwrap().kind,
            Kind::JsDocOptionalType(_)
        ));
        assert!(s.log.token(1).unwrap().kind == TokenKind::Star);
    }
}

#[test]
fn jsx_entry_preserves_matching_and_mismatched_closers() {
    let mut s = Parser::empty(Mode::Tsx);
    assert!(matches!(
        recursive::parse_jsx_element(b"<A></A>", &mut s, request()),
        Ok(Value::Node(n)) if n.span.stop == 7
    ));
    let mut s = Parser::empty(Mode::Tsx);
    assert!(matches!(
        recursive::parse_jsx_element(b"<A><B></A>", &mut s, request()),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
    ));
}
