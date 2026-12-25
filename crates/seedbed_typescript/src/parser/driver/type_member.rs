use super::parameter::{Front, start_byte};
use super::{Frame, Reply, SignatureFrame, Step, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::modifier_list::read_modifier_list;
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Accessor,
    Index,
    Named,
}

pub(super) fn start(q: Request) -> Step {
    Step::Call(
        Rule::Node(NodeRule::CallSignature),
        q,
        Frame::Signatures(Box::new(SignatureFrame::MemberSignature(q))),
    )
}

fn request(q: Request, front: Front, phase: Phase) -> Step {
    let target = match phase {
        Phase::Accessor => NodeRule::AccessorSignature,
        Phase::Index => NodeRule::IndexSignature,
        Phase::Named => NodeRule::NamedSignature,
    };
    Step::Call(
        Rule::Node(target),
        q,
        Frame::Signatures(Box::new(SignatureFrame::MemberBody(q, front, phase))),
    )
}

fn modifiers(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    match read_modifier_list(src, state, q) {
        Ok(items) => request(
            Request {
                pos: items.span.stop,
                ..q
            },
            Front {
                saved,
                first: start_byte(state, &items),
                mods: Some(items),
            },
            Phase::Accessor,
        ),
        Err(ParseError::Miss) => request(
            q,
            Front {
                saved,
                first: q.pos,
                mods: None,
            },
            Phase::Accessor,
        ),
        Err(e) => failed(e),
    }
}

pub(super) fn after_signature(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => modifiers(src, state, q),
        other => Step::Done(other),
    }
}

fn wrap(state: &mut Parser, q: Request, front: Front, item: Parsed) -> Step {
    match front.mods {
        None => Step::Done(Ok(Value::Node(item))),
        Some(mods) => publish(
            state,
            Node {
                span: Span {
                    start: front.first,
                    stop: item.span.stop,
                },
                context: q.context,
                kind: Kind::ModifiedTypeMember(mods, item.id),
            },
        ),
    }
}

pub(super) fn after_body(
    state: &mut Parser,
    q: Request,
    front: Front,
    phase: Phase,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(item)) => wrap(state, q, front, item),
        Err(StageError::Parse(ParseError::Miss)) => match phase {
            Phase::Accessor => request(q, front, Phase::Index),
            Phase::Index => request(q, front, Phase::Named),
            Phase::Named => {
                state.log.rewind(front.saved);
                failed(ParseError::Miss)
            }
        },
        Err(StageError::Pending(target)) => pending(state, front.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{ItemsRule, Mode, NodeRule, ParseError, Rule};

    const MEMBER: Rule = Rule::Node(NodeRule::TypeMember);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn attaches_modifiers_only_to_the_chosen_body() {
        let mut s = Parser::empty(Mode::Ts);
        let src = b" /* */ readonly x?: number;";
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, request(), MEMBER) else {
            panic!("expected a property signature")
        };
        let Kind::ModifiedTypeMember(mods, key) = &s.node(n.id).unwrap().kind else {
            panic!("expected modifiers")
        };
        assert_eq!((n.span.start, n.span.stop), (7, src.len()));
        assert_eq!(
            (mods.span.start, mods.span.stop, mods.values.len()),
            (0, 15, 1)
        );
        assert!(matches!(
            s.node(*key).unwrap().kind,
            Kind::PropertySignature(_, Some(_), Some(_), None)
        ));
        assert_eq!(s.log.checkpoint(), 6);

        let mut s = Parser::empty(Mode::Tsx);
        let Ok(Value::Node(n)) = probe_incremental(b"readonly: T", &mut s, request(), MEMBER)
        else {
            panic!("expected a keyword as name")
        };
        assert!(matches!(
            s.node(n.id).unwrap().kind,
            Kind::PropertySignature(..)
        ));
    }

    #[test]
    fn rolls_back_a_rejected_body_and_all_prior_members_when_suspended() {
        let mut s = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"readonly *", &mut s, request(), MEMBER),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), 0);

        let mut s = Parser::empty(Mode::Tsx);
        assert!(matches!(
            suspend_declaration(
                b"x; readonly [x=>{class C{}}]: number",
                &mut s,
                request(),
                Rule::Items(ItemsRule::TypeMemberList),
            ),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 0);
    }
}
