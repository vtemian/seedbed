use super::list::{self, Head};
use super::{BindingFrame, Frame, Reply, Step, array, cursor, failed, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Owner {
    Binding,
    Elements,
}

fn element(head: Head) -> Step {
    let child = Request {
        pos: head.items.span.stop,
        depth: head.depth,
        context: Context {
            allow_in: true,
            ..head.context
        },
    };
    Step::Call(
        Rule::Node(NodeRule::BindingElement),
        child,
        Frame::Bindings(BindingFrame::ArrayBinding(head)),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let left = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if left.kind != TokenKind::LeftBracket {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let span = left.span;
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    element(list::begin(saved, inner, span))
}

fn append(head: Head, item: Parsed, stop: usize, trailing: bool, owner: Owner) -> Step {
    let next = list::append(head, item, stop, trailing);
    match owner {
        Owner::Binding => element(next),
        Owner::Elements => array::next(next),
    }
}

fn omitted(state: &Parser, id: NodeId) -> bool {
    match state.node(id) {
        Some(n) => matches!(n.kind, Kind::OmittedExpression),
        None => false,
    }
}

fn separator(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    entry: cursor::Read,
    owner: Owner,
) -> Step {
    let item = entry.node;
    let offset = entry.stop;
    let next = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if next.kind == TokenKind::Comma {
        let stop = next.span.stop;
        if let Err(e) = state.log.push(next) {
            return failed(e);
        }
        append(head, item, stop, true, owner)
    } else if next.kind == TokenKind::RightBracket {
        append(head, item, offset, false, owner)
    } else {
        failed(ParseError::SyntaxError { offset })
    }
}

fn close(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    let offset = head.items.span.stop;
    let right = match scan(src, offset, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if right.kind != TokenKind::RightBracket {
        return failed(ParseError::SyntaxError { offset });
    }
    let span = Span {
        start: head.start,
        stop: right.span.stop,
    };
    if let Err(e) = state.log.push(right) {
        return failed(e);
    }
    publish(
        state,
        Node {
            span,
            context: head.context,
            kind: Kind::ArrayBindingPattern(head.items),
        },
    )
}

pub(super) fn after_element(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    reply: Reply,
    owner: Owner,
) -> Step {
    match reply {
        Ok(Value::At(item, stop)) => {
            if omitted(state, item.id) {
                append(head, item, stop, true, owner)
            } else {
                separator(src, state, head, cursor::Read { node: item, stop }, owner)
            }
        }
        Ok(Value::Node(item)) => separator(
            src,
            state,
            head,
            cursor::Read {
                node: item,
                stop: item.span.stop,
            },
            owner,
        ),
        Err(StageError::Parse(ParseError::Miss)) => match owner {
            Owner::Binding => close(src, state, head),
            Owner::Elements => Step::Done(Ok(Value::Items(head.items))),
        },
        Err(StageError::Pending(target)) => {
            state.log.rewind(head.saved);
            Step::Done(Err(StageError::Pending(target)))
        }
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use super::{NodeRule, Rule};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, ParseError, TokenKind};

    const ARRAY: Rule = Rule::Node(NodeRule::ArrayBindingPattern);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn closing_bracket_still_requires_an_element_attempt() {
        for src in ["[]", "[,]", "[x]", "[x,]"] {
            for depth in 0..4 {
                let mut state = Parser::empty(Mode::Ts);
                assert!(matches!(
                    probe_incremental(src.as_bytes(), &mut state, request(depth), ARRAY),
                    Err(StageError::Parse(ParseError::Exhausted))
                ));
            }
            let mut state = Parser::empty(Mode::Tsx);
            assert!(probe_incremental(src.as_bytes(), &mut state, request(4), ARRAY).is_ok());
        }
    }

    #[test]
    fn pending_inside_a_list_restores_the_live_prefix() {
        for src in [
            "p [x,,...{[k=>{class C{}}]:x}]",
            "p [x, {k:v=y=>{class C{}}}]",
            "p [x,,y=v=>{class C{}}]",
        ] {
            let src = src.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let q = Request {
                pos: 1,
                ..request(32)
            };
            assert!(matches!(
                suspend_declaration(src, &mut state, q, ARRAY),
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

    #[test]
    fn nested_patterns_close_with_elision_rest_and_yield_default() {
        let src = b"[[x=yield],,...[y],]";
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = request(8);
        q.context.yield_context = true;
        let Ok(Value::Node(root)) = probe_incremental(src, &mut state, q, ARRAY) else {
            panic!("expected nested array bindings")
        };
        let Kind::ArrayBindingPattern(items) = &state.node(root.id).unwrap().kind else {
            panic!("expected array items")
        };
        assert_eq!(items.values.len(), 3);
        assert!(items.trailing_comma);
        let first = state.node(items.values[0]).unwrap();
        let Kind::BindingElement { name, .. } = first.kind else {
            panic!("expected an array binding element")
        };
        let Kind::ArrayBindingPattern(inner) = &state.node(name).unwrap().kind else {
            panic!("expected the first nested array")
        };
        let item = state.node(inner.values[0]).unwrap();
        let Kind::BindingElement {
            initializer: Some(id),
            ..
        } = item.kind
        else {
            panic!("expected a nested default")
        };
        assert!(matches!(
            state.node(id).unwrap().kind,
            Kind::YieldExpression(None, None)
        ));
        let hole = state.node(items.values[1]).unwrap();
        assert!(matches!(hole.kind, Kind::OmittedExpression));
        assert_eq!((hole.span.start, hole.span.stop), (11, 11));
        assert!(matches!(
            state.node(items.values[2]).unwrap().kind,
            Kind::BindingElement {
                dot_dot_dot_token: Some(_),
                ..
            }
        ));
        assert_eq!(state.log.checkpoint(), 14);
    }

    #[test]
    fn opener_misses_and_committed_errors_use_the_entry_cursors() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" {}", &mut state, request(1), ARRAY),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"[x  y]", &mut state, request(4), ARRAY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
        ));
        assert!(matches!(
            probe_incremental(b"[/*", &mut state, request(2), ARRAY),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 3 }
            )))
        ));
        assert!(matches!(
            probe_incremental(b"[ !", &mut state, request(4), ARRAY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 1 }))
        ));
        assert!(matches!(
            probe_incremental(b"[... !]", &mut state, request(4), ARRAY),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 4 }))
        ));
    }

    #[test]
    fn a_final_child_miss_closes_the_list_in_the_outer_context() {
        for (src, count, stop, trailing, tokens) in [
            (" [ ]", 0, 2, false, 2),
            (" [ , ]", 1, 4, true, 3),
            (" [ x ]", 1, 4, false, 3),
            (" [ ,x, ...y, ]", 3, 12, true, 8),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = src.as_bytes();
            let mut q = request(4);
            q.context.allow_in = false;
            let Ok(Value::Node(value)) = probe_incremental(src, &mut state, q, ARRAY) else {
                panic!("expected a complete binding pattern")
            };
            let parent = state.node(value.id).unwrap();
            assert!(!parent.context.allow_in);
            assert_eq!((parent.span.start, parent.span.stop), (1, src.len()));
            let Kind::ArrayBindingPattern(items) = &parent.kind else {
                panic!("expected array items")
            };
            assert_eq!((items.span.start, items.span.stop), (2, stop));
            assert_eq!(items.trailing_comma, trailing);
            assert_eq!(items.values.len(), count);
            for &id in &items.values {
                assert!(state.node(id).unwrap().context.allow_in);
            }
            assert_eq!(state.log.checkpoint(), tokens);
        }
    }
}
