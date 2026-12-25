use super::type_reference::{self, Head};
use super::{Step, failed};
use crate::error::ParseError;
use crate::parser::entity::read_entity_name;
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::named::property_word;
use crate::parser::qualified::read_qualified_name;
use crate::parser::reader::{Input, scan};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

fn last_dot(
    src: Input<'_, '_>,
    state: &mut Parser,
    hole: Parsed,
    pos: usize,
) -> Result<(Parsed, usize), ParseError> {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Dot {
        let stop = item.span.stop;
        state.log.push(item)?;
        Ok((hole, stop))
    } else {
        Ok((hole, pos))
    }
}

fn recover(
    src: Input<'_, '_>,
    state: &mut Parser,
    mut q: Request,
    hole: Parsed,
) -> Result<(Parsed, usize), ParseError> {
    loop {
        let saved = state.log.checkpoint();
        match read_qualified_name(src, state, q) {
            Ok(right) => q.pos = right.span.stop,
            Err(ParseError::Miss | ParseError::SyntaxError { .. } | ParseError::Lexical(_)) => {
                state.log.rewind(saved);
                return last_dot(src, state, hole, q.pos);
            }
            Err(e) => return Err(e),
        }
    }
}

fn missing(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
) -> Result<(Parsed, usize), ParseError> {
    let hole = state.push(Node {
        span: Span {
            start: q.pos,
            stop: q.pos,
        },
        context: q.context,
        kind: Kind::MissingTypeReference,
    })?;
    recover(src, state, q, hole)
}

pub(super) fn required(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
) -> Result<(Parsed, usize), ParseError> {
    match read_entity_name(src, state, q) {
        Err(ParseError::Miss) => Err(ParseError::SyntaxError { offset: q.pos }),
        result => result,
    }
}

fn subject(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    next: &Token,
) -> Result<(Parsed, usize), ParseError> {
    if !property_word(next.kind) {
        if q.context.type_probe {
            return missing(src, state, q);
        }
        if next.kind != TokenKind::Eof {
            return Err(ParseError::SyntaxError {
                offset: next.span.start,
            });
        }
    }
    required(src, state, q)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let keyword = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if keyword.kind != TokenKind::KwTypeof {
        return failed(ParseError::Miss);
    }
    if invalid_escape(inner.context, keyword.flags) {
        return failed(ParseError::SyntaxError {
            offset: keyword.span.start,
        });
    }
    let q = Request {
        pos: keyword.span.stop,
        ..inner
    };
    let next = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::KwImport {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let start = keyword.span.start;
    if let Err(e) = state.log.push(keyword) {
        return failed(e);
    }
    let (name, pos) = match subject(src, state, q, &next) {
        Ok(pair) => pair,
        Err(e) => return failed(e),
    };
    type_reference::tail(
        src,
        state,
        Head {
            saved,
            inner: Request { pos, ..q },
            start,
            name: name.id,
            query: true,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{DelimitedRule, Mode, NodeRule, ParseError, Rule};

    const QUERY: Rule = Rule::Node(NodeRule::TypeQuery);

    fn request(depth: usize, probe: bool) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                type_probe: probe,
                ..Context::root()
            },
        }
    }

    #[test]
    fn only_a_same_line_single_angle_attaches_to_a_type_query() {
        check_query_spans(Mode::Ts);
        check_query_spans(Mode::Tsx);
    }

    fn check_query_spans(mode: Mode) {
        for (text, name, stop, count) in [
            (" typeof if", 10, 10, None),
            (" typeof #x", 10, 10, None),
            (" typeof A.π<number,>", 12, 21, Some(1)),
            (" typeof A.<number>", 9, 18, Some(1)),
            (" typeof F<>", 9, 11, Some(0)),
            (" typeof F\n<number>", 9, 9, None),
            (" typeof F << T", 9, 9, None),
        ] {
            let mut s = Parser::empty(mode);
            let Ok(Value::Node(n)) =
                probe_incremental(text.as_bytes(), &mut s, request(64, false), QUERY)
            else {
                panic!("expected a query in {text}")
            };
            assert_eq!((n.span.start, n.span.stop), (1, stop), "{text}");
            let Kind::TypeQuery(id, ref args) = s.node(n.id).unwrap().kind else {
                panic!("expected a type query")
            };
            assert_eq!(s.node(id).unwrap().span.stop, name);
            assert_eq!(args.as_ref().map(|a| a.values.len()), count);
        }
    }

    #[test]
    fn missing_subject_discards_qualified_values_but_keeps_tokens() {
        for (src, stop, count) in [
            ("typeof", 6, 1),
            ("typeof ;", 6, 1),
            ("typeof .X.Y", 11, 5),
            ("typeof .<number>", 16, 5),
            ("typeof .X<number>", 17, 6),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut s, request(64, true), QUERY)
            else {
                panic!("expected query recovery in {src}")
            };
            assert_eq!(n.span.stop, stop);
            assert_eq!(s.log.checkpoint(), count);
            let Kind::TypeQuery(id, ref args) = s.node(n.id).unwrap().kind else {
                panic!("expected a query")
            };
            assert_eq!(args.is_some(), src.contains('<'));
            let hole = s.node(id).unwrap();
            assert!(matches!(hole.kind, Kind::MissingTypeReference));
            assert_eq!((hole.span.start, hole.span.stop), (6, 6));
        }
    }

    #[test]
    fn guarded_import_strict_errors_and_recovery_depth() {
        let mut s = Parser::empty(Mode::Tsx);
        for src in ["x", "typeof import('fs')", r"type\u006ff import('fs')"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1, true), QUERY),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
        for (src, offset) in [("typeof .X", 7), ("typeof  ", 6), (r" type\u006ff X", 1)] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, false), QUERY),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
        }
        for src in ["typeof /*", "typeof . /*"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(64, true), QUERY),
                Err(StageError::Parse(ParseError::Lexical(_)))
            ));
        }
        for (src, depth) in [("typeof ;", 2), ("typeof X", 4)] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(depth - 1, true), QUERY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(probe_incremental(src.as_bytes(), &mut s, request(depth, true), QUERY).is_ok());
        }
    }

    #[test]
    fn suspended_arguments_rewind_through_the_subject_and_keyword() {
        let mut s = Parser::empty(Mode::Tsx);
        let src = b"x typeof A.B<T>";
        let mut q = request(64, false);
        assert!(probe_incremental(src, &mut s, q, Rule::Node(NodeRule::BindingIdentifier)).is_ok());
        q.pos = 1;
        let Step::Call(Rule::Delimited(DelimitedRule::TypeArguments), child, frame) =
            enter(src, &mut s, q, QUERY)
        else {
            panic!("expected attached type arguments")
        };
        assert_eq!((child.pos, child.depth, s.log.checkpoint()), (12, 63, 5));
        let target = Rule::Node(NodeRule::ImportType);
        assert!(matches!(
            resume(src, &mut s, frame, Err(StageError::Pending(target))),
            Step::Done(Err(StageError::Pending(Rule::Node(NodeRule::ImportType))))
        ));
        assert_eq!(s.log.checkpoint(), 1);
    }
}
