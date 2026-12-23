use super::probe_incremental;
use crate::full::{Context, Parser, Request, StageError, Value};
use crate::{DelimitedRule, Mode, ParseError, Rule};

const PARAMETERS: Rule = Rule::Delimited(DelimitedRule::IndexParameters);

fn request(probe: bool) -> Request {
    Request {
        pos: 0,
        depth: 64,
        context: Context {
            type_probe: probe,
            parameter_outer_await: true,
            ..Context::root()
        },
    }
}

#[test]
fn delimiters_belong_to_the_outer_span() {
    for mode in [Mode::Ts, Mode::Tsx] {
        let src = b"  [ key: string,  ]: number,";
        let mut s = Parser::empty(mode);
        let Ok(Value::Delimited(span, params)) =
            probe_incremental(src, &mut s, request(false), PARAMETERS)
        else {
            panic!("expected index parameters")
        };
        assert_eq!((span.start, span.stop), (2, 19));
        assert_eq!((params.span.start, params.span.stop), (3, 16));
        assert!(params.trailing_comma);
        let [key] = params.values.as_slice() else {
            panic!("expected one parameter")
        };
        assert!(!s.node(*key).unwrap().context.parameter_outer_await);
    }
}

#[test]
fn probe_closing_keeps_the_actual_cursor() {
    let mut s = Parser::empty(Mode::Ts);
    let src = b"[k: string /* */ }";
    assert!(matches!(
        probe_incremental(src, &mut s, request(false), PARAMETERS),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 17 }))
    ));
    let mut s = Parser::empty(Mode::Ts);
    let Ok(Value::Delimited(span, ps)) = probe_incremental(src, &mut s, request(true), PARAMETERS)
    else {
        panic!("expected a missing bracket")
    };
    assert_eq!((span.stop, ps.span.stop), (10, 10));
    assert_eq!(s.log.checkpoint(), 4);
}
