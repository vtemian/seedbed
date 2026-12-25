use super::{Frame, Reply, Step, TypeFrame, cursor, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::primary::read_property_identifier;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, TokenKind};
use alloc::boxed::Box;

pub(super) struct Head {
    saved: usize,
    child: Request,
    name: Parsed,
}

pub(super) fn finish(state: &mut Parser, head: &Head, reply: Reply) -> Step {
    let ty = match reply {
        Ok(value) => match cursor::unpack(&value) {
            Some(item) => item,
            None => return Step::Done(Ok(value)),
        },
        Err(StageError::Parse(ParseError::Miss)) => {
            return failed(ParseError::SyntaxError {
                offset: head.name.span.stop,
            });
        }
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    publish(
        state,
        Node {
            span: Span {
                start: head.name.span.start,
                stop: ty.stop,
            },
            context: head.child.context,
            kind: Kind::TypeParameter {
                modifiers: None,
                name: head.name.id,
                constraint: Some(ty.node.id),
                default_type: None,
                expression: None,
            },
        },
    )
}

fn keyword(src: Input<'_, '_>, state: &mut Parser, q: Request, saved: usize, name: Parsed) -> Step {
    let kw = match scan(src, name.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwIn || invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let child = Request {
        pos: kw.span.stop,
        ..q
    };
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        child,
        Frame::Types(Box::new(TypeFrame::MappedConstraint(Head {
            saved,
            child,
            name,
        }))),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match read_property_identifier(src, state, q) {
        Ok(name) => keyword(src, state, q, saved, name),
        Err(e) => failed(e),
    }
}

pub(super) fn remap(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let kw = match scan(src, q.pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if kw.kind != TokenKind::KwAs {
        return failed(ParseError::Miss);
    }
    if invalid_escape(q.context, kw.flags) {
        return failed(ParseError::SyntaxError {
            offset: kw.span.start,
        });
    }
    let pos = kw.span.stop;
    let saved = state.log.checkpoint();
    if let Err(e) = state.log.push(kw) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::Type),
        Request { pos, ..q },
        Frame::Cut(saved, pos),
    )
}

#[cfg(test)]
mod tests {
    use super::super::{
        Step, enter_plain as enter, probe_incremental, resume_plain as resume, suspend_declaration,
    };
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    const BINDER: Rule = Rule::Node(NodeRule::MappedTypeParameter);
    const REMAP: Rule = Rule::Node(NodeRule::Remap);

    fn request(type_probe: bool) -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                type_probe,
                ..Context::root()
            },
        }
    }

    fn check_constraint_spans(mode: Mode) {
        for (text, probe) in [(" π in keyof T", false), (" π in .Y", true)] {
            let mut s = Parser::empty(mode);
            let result = probe_incremental(text.as_bytes(), &mut s, request(probe), BINDER);
            let Ok(Value::Node(n)) = result else {
                panic!("expected a mapped parameter")
            };
            assert_eq!((n.span.start, n.span.stop), (1, text.len()));
            let Kind::TypeParameter {
                modifiers: None,
                name,
                constraint: Some(ty),
                default_type: None,
                expression: None,
            } = s.node(n.id).unwrap().kind
            else {
                panic!("wrong parameter shape")
            };
            assert_eq!(s.node(name).unwrap().span.stop, " π".len());
            let end = if probe { " π in".len() } else { text.len() };
            assert_eq!(s.node(ty).unwrap().span.stop, end);
        }
    }

    #[test]
    fn constraints_end_at_the_cursor_but_remaps_return_the_type_itself() {
        for mode in [Mode::Ts, Mode::Tsx] {
            check_constraint_spans(mode);
            let mut s = Parser::empty(mode);
            let Ok(Value::At(n, pos)) = probe_incremental(b"as .Y", &mut s, request(true), REMAP)
            else {
                panic!("expected a recovered remap")
            };
            assert_eq!((n.span.start, n.span.stop, pos), (2, 2, 5));
        }
    }

    #[test]
    fn escapes_depend_on_the_probe_and_the_keyword_is_required_only_after_a_name() {
        for (text, rule, start) in [(r"K \u0069n number", BINDER, 2), (r"\u{61}s T", REMAP, 0)] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut s, request(false), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == start
            ));
            assert!(matches!(
                probe_incremental(src, &mut s, request(true), rule),
                Ok(Value::Node(n)) if n.span.stop == src.len()
            ));
        }
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b" /*x*/ ]", &mut s, request(false), REMAP),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);
        assert!(matches!(
            probe_incremental(b"K /*x*/ ]", &mut s, request(false), BINDER),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
        ));
    }

    #[test]
    fn child_misses_use_their_own_cut_anchors() {
        for (text, rule, anchor) in [("K /*x*/ in", BINDER, 1), (" as", REMAP, 3)] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Tsx);
            let mut q = request(false);
            q.depth = 1;
            assert!(matches!(
                probe_incremental(src, &mut s, q, rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            q.depth = 2;
            let Step::Call(Rule::Node(NodeRule::Type), child, frame) = enter(src, &mut s, q, rule)
            else {
                panic!("expected a type child")
            };
            assert_eq!((child.pos, child.depth), (text.len(), 1));
            let miss = Err(StageError::Parse(ParseError::Miss));
            assert!(matches!(
                resume(src, &mut s, frame, miss),
                Step::Done(Err(StageError::Parse(ParseError::SyntaxError { offset })))
                    if offset == anchor
            ));
        }
    }

    #[test]
    fn pending_constraints_and_remaps_preserve_the_incoming_log() {
        for (text, rule) in [
            ("p K in {get x(){class C{}}}", BINDER),
            ("p as {get x(){class C{}}}", REMAP),
        ] {
            let src = text.as_bytes();
            let mut s = Parser::empty(Mode::Ts);
            let mut q = request(false);
            let id = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut s, q, id).is_ok());
            q.pos = 1;
            assert!(matches!(
                suspend_declaration(src, &mut s, q, rule),
                Err(StageError::Pending(Rule::Node(
                    NodeRule::ExportedDeclaration
                )))
            ));
            assert_eq!(s.log.checkpoint(), 1);
            assert!(s.log.token(1).is_none());
        }
    }
}
