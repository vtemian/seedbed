use super::{Frame, Next, Reply, Step, cursor, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, Parser, Request};
use crate::parser::primary::record;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Form {
    Computed,
    Element,
}

pub(super) struct Head {
    saved: usize,
    context: Context,
    left: Span,
    form: Form,
}

fn property_literal(kind: TokenKind, braced: bool) -> Option<Kind> {
    if kind == TokenKind::NumericLiteral {
        Some(Kind::NumericLiteral)
    } else if kind == TokenKind::BigIntLiteral {
        Some(Kind::BigIntLiteral)
    } else if kind == TokenKind::StringLiteral {
        Some(Kind::StringLiteral {
            extended_unicode_escape: braced,
        })
    } else {
        None
    }
}

pub(super) fn property_name(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let item = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let Some(kind) = property_literal(item.kind, item.flags.braced) else {
        return Step::Call(
            Rule::Node(NodeRule::ComputedName),
            inner,
            Frame::Retry(inner, Next::PropertyPrivate),
        );
    };
    match record(state, inner.context, item, kind) {
        Ok(node) => Step::Done(Ok(Value::Node(node))),
        Err(e) => failed(e),
    }
}

pub(super) fn bracket(src: Input<'_, '_>, state: &mut Parser, inner: Request, form: Form) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftBracket {
        return failed(ParseError::Miss);
    }
    let head = Head {
        saved: state.log.checkpoint(),
        context: inner.context,
        left: left.span,
        form,
    };
    let child = Request {
        pos: left.span.stop,
        depth: inner.depth,
        context: Context {
            allow_in: true,
            ..inner.context
        },
    };
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Expression),
        child,
        Frame::Bracket(head),
    )
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: &Head, child: cursor::Read) -> Step {
    let offset = child.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightBracket {
        let offset = match head.form {
            Form::Computed => offset,
            Form::Element => right.span.start,
        };
        return failed(ParseError::SyntaxError { offset });
    }
    let span = Span {
        start: head.left.start,
        stop: right.span.stop,
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    match head.form {
        Form::Computed => publish(
            state,
            Node {
                span,
                context: head.context,
                kind: Kind::ComputedPropertyName(child.node.id),
            },
        ),
        Form::Element => Step::Done(Ok(Value::At(child.node, span.stop))),
    }
}

pub(super) fn finish(src: Input<'_, '_>, state: &mut Parser, head: &Head, reply: Reply) -> Step {
    match reply {
        Ok(x) => match cursor::unpack(&x) {
            Some(child) => close(src, state, head, child),
            None => Step::Done(Ok(x)),
        },
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError {
            offset: head.left.stop,
        }),
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
pub(super) fn bracket_plain(src: &[u8], state: &mut Parser, inner: Request, form: Form) -> Step {
    bracket(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        inner,
        form,
    )
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, resume_plain as resume, suspend_declaration};
    use super::{Form, NodeRule, Rule, Step, bracket_plain as bracket};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, ParseError, TokenKind};
    use core::mem::discriminant;

    const PROPERTY: Rule = Rule::Node(NodeRule::PropertyName);
    const COMPUTED: Rule = Rule::Node(NodeRule::ComputedName);
    const ELEMENT: Rule = Rule::Node(NodeRule::ElementAccess);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn only_literals_finish_without_a_child() {
        for (src, expected) in [
            (" 0x2a", Kind::NumericLiteral),
            (" 12n", Kind::BigIntLiteral),
            (
                " '\\u{61}'",
                Kind::StringLiteral {
                    extended_unicode_escape: true,
                },
            ),
            (
                " 'x'",
                Kind::StringLiteral {
                    extended_unicode_escape: false,
                },
            ),
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(1), PROPERTY)
            else {
                panic!("expected a property literal")
            };
            let node = state.node(p.id).unwrap();
            assert_eq!(discriminant(&node.kind), discriminant(&expected));
            if let Kind::StringLiteral {
                extended_unicode_escape,
            } = node.kind
            {
                assert_eq!(extended_unicode_escape, src.contains(&b'{'));
            }
            assert_eq!((p.span.start, p.span.stop), (1, src.len()));
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn words_and_private_names_retry_at_one_shared_depth() {
        for src in ["x", "true", "null", "class", "#x"] {
            let mut state = Parser::empty(Mode::Ts);
            let src = src.as_bytes();
            assert!(matches!(
                probe_incremental(src, &mut state, request(1), PROPERTY),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(2), PROPERTY)
            else {
                panic!("expected a property identifier")
            };
            let node = state.node(p.id).unwrap();
            if src == b"#x" {
                assert!(matches!(node.kind, Kind::PrivateIdentifier));
            } else {
                assert!(matches!(node.kind, Kind::Identifier));
            }
            assert_eq!(state.log.checkpoint(), 1);
        }
    }

    #[test]
    fn lexical_errors_precede_child_calls_and_plain_misses_keep_the_cursor() {
        for rule in [COMPUTED, ELEMENT, PROPERTY] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(b"/*", &mut state, request(0), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert!(matches!(
                probe_incremental(b"/*", &mut state, request(1), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 2 }
                )))
            ));
            assert!(matches!(
                probe_incremental(b" /x/", &mut state, request(2), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn pending_expression_rewinds_the_bracket_without_retrying() {
        for (rule, depth) in [(COMPUTED, 4), (ELEMENT, 4), (PROPERTY, 5)] {
            let mut short = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"[x]", &mut short, request(depth - 1), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"[/*", &mut state, request(depth), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 3 }
                )))
            ));
            for src in [
                "p [(x:{[K in T]: U; get x(){class C{}}})=>x]",
                "p [(x): {[K in T]: U; get x(){class C{}}} => x]",
            ] {
                let mut state = Parser::empty(Mode::Tsx);
                let src = src.as_bytes();
                let name = Rule::Node(NodeRule::IdentifierReference);
                assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
                let q = Request {
                    pos: 1,
                    ..request(64)
                };
                assert!(matches!(
                    suspend_declaration(src, &mut state, q, rule),
                    Err(StageError::Pending(Rule::Node(
                        NodeRule::ExportedDeclaration
                    )))
                ));
                assert_eq!(state.log.checkpoint(), 1);
                assert!(matches!(
                    state.log.token(0).unwrap().kind,
                    TokenKind::Identifier
                ));
                assert!(state.log.token(1).is_none());
            }
        }
    }

    #[test]
    fn bracketed_names_require_an_expression_even_in_element_access() {
        for rule in [COMPUTED, PROPERTY, ELEMENT] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(b"[]", &mut state, request(32), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 1 }))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let mut state = Parser::empty(Mode::Ts);
            let result = probe_incremental(b"[x]", &mut state, request(32), rule);
            if matches!(rule, Rule::Node(NodeRule::ElementAccess)) {
                assert!(matches!(result, Ok(Value::At(index, 3)) if index.span.stop == 2));
            } else {
                assert!(matches!(result, Ok(Value::Node(key)) if key.span.stop == 3));
            }
            assert_eq!(state.log.checkpoint(), 3);
        }
    }

    #[test]
    fn computed_expression_restores_in_and_stops_before_the_close() {
        for (rule, depth) in [(COMPUTED, 4), (PROPERTY, 5)] {
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(depth);
            q.context.allow_in = false;
            q.context.yield_context = true;
            let src = b"[yield,yield ]:";
            let Ok(Value::Node(key)) = probe_incremental(src, &mut state, q, rule) else {
                panic!("expected a computed key")
            };
            let node = state.node(key.id).unwrap();
            let Kind::ComputedPropertyName(id) = node.kind else {
                panic!("expected a computed name")
            };
            assert!(!node.context.allow_in);
            assert_eq!(node.span.stop, 14);
            let expression = state.node(id).unwrap();
            assert!(matches!(expression.kind, Kind::BinaryExpression(..)));
            assert!(expression.context.allow_in);
            assert_eq!((expression.span.start, expression.span.stop), (1, 12));
            assert_eq!(state.log.checkpoint(), 5);
        }
    }

    #[test]
    fn element_access_keeps_the_inner_span_and_returns_the_closing_cursor() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(4);
        q.context.allow_in = false;
        q.context.decorator = true;
        q.context.yield_context = true;
        let src = b" [ yield,yield /*end*/ ]!";
        let Ok(Value::At(index, cursor)) = probe_incremental(src, &mut state, q, ELEMENT) else {
            panic!("expected an element index")
        };
        assert_eq!((index.span.start, index.span.stop), (3, 14));
        assert_eq!(cursor, src.len() - 1);
        let expression = state.node(index.id).unwrap();
        assert!(matches!(expression.kind, Kind::BinaryExpression(..)));
        assert!(expression.context.allow_in && !expression.context.decorator);
        assert_eq!((expression.span.start, expression.span.stop), (3, 14));
        assert_eq!(state.log.checkpoint(), 5);
        let right = state.log.token(4).unwrap();
        assert!(matches!(right.kind, TokenKind::RightBracket));
        assert_eq!(right.span.stop, cursor);
    }

    #[test]
    fn element_access_blames_the_unexpected_token_after_trivia() {
        for (text, at) in [("[yield /*π*/ }", 14), ("[yield   ", 9), ("[yield\n)", 7)] {
            let src = text.as_bytes();
            for (rule, expected) in [(COMPUTED, 6), (ELEMENT, at)] {
                let mut state = Parser::empty(Mode::Ts);
                let mut q = request(4);
                q.context.yield_context = true;
                assert!(matches!(
                    probe_incremental(src, &mut state, q, rule),
                    Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected
                ));
                assert_eq!(state.log.checkpoint(), 2);
            }
        }
    }

    fn with_identifier(src: &[u8], state: &mut Parser, form: Form) -> Step {
        let mut inner = request(1);
        inner.context.allow_in = false;
        let Step::Call(Rule::Node(NodeRule::Expression), child, frame) =
            bracket(src, state, inner, form)
        else {
            panic!("expected an expression call")
        };
        assert_eq!(child.depth, inner.depth);
        assert!(child.context.allow_in);
        let target = Rule::Node(NodeRule::IdentifierReference);
        let reply = probe_incremental(src, state, child, target);
        resume(src, state, frame, reply)
    }

    #[test]
    fn computed_parent_restores_the_original_context() {
        let mut state = Parser::empty(Mode::Tsx);
        let Step::Done(Ok(Value::Node(p))) =
            with_identifier(b" [ x ]:", &mut state, Form::Computed)
        else {
            panic!("expected a computed name")
        };
        let node = state.node(p.id).unwrap();
        assert_eq!((node.span.start, node.span.stop), (1, 6));
        assert!(!node.context.allow_in);
        let Kind::ComputedPropertyName(id) = node.kind else {
            panic!("expected the expression child")
        };
        let child = state.node(id).unwrap();
        assert!(child.context.allow_in);
        assert_eq!((child.span.start, child.span.stop), (3, 4));
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn both_bracket_forms_cut_the_child_and_preserve_closing_lexical_errors() {
        for form in [Form::Computed, Form::Element] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                with_identifier(b"[  ]", &mut state, form),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                    offset: 1
                })))
            ));
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                with_identifier(b"[x /*", &mut state, form),
                Step::Done(Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 5 }
                ))))
            ));
            assert_eq!(state.log.checkpoint(), 2);
        }
    }
}
