use super::groups_join::join;
use super::{Frame, Reply, Step, failed, groups_static, list, parameter, parameter_probe, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Items, Parser, Request};
use crate::parser::modifier_list::{read_modifier_list, read_modifier_rest};
use crate::parser::reader::Input;
use crate::parser::rule::{ItemsRule, Rule};
use alloc::boxed::Box;

pub(super) enum Target {
    Parameter,
    Probe(list::Head),
    Object(super::object_entry::Start),
    ClassElement,
    ClassExpression,
    Declaration(bool),
}

pub(super) struct Head {
    pub(super) saved: usize,
    pub(super) inner: Request,
    pub(super) target: Target,
}

impl Head {
    fn at(&self, pos: usize) -> Request {
        let mut q = self.inner;
        q.pos = pos;
        if matches!(self.target, Target::ClassElement) {
            q.context.permit_const_modifier = true;
            q.context.stop_at_static_block = true;
        } else if !matches!(
            self.target,
            Target::Object(_) | Target::ClassExpression | Target::Declaration(_)
        ) {
            q.context.await_context = q.context.parameter_outer_await;
        }
        q
    }
}

pub(super) struct Middle {
    head: Head,
    items: Items,
    seen: bool,
}

pub(super) fn start(state: &Parser, inner: Request) -> Step {
    begin(Head {
        saved: state.log.checkpoint(),
        inner,
        target: Target::Parameter,
    })
}

pub(super) fn begin(head: Head) -> Step {
    Step::Call(
        Rule::Items(ItemsRule::DecoratorList),
        head.at(head.inner.pos),
        Frame::GroupFirst(Box::new(head)),
    )
}

fn complete(src: Input<'_, '_>, s: &mut Parser, h: Head, mods: Option<Items>) -> Step {
    match h.target {
        Target::Probe(list) => parameter_probe::after_groups(src, s, list, mods),
        Target::Declaration(exported) => {
            super::declaration::after_groups(src, s, h.inner, (h.saved, exported), mods)
        }
        Target::Parameter => parameter::after_groups(src, s, &h, mods),
        Target::Object(entry) => super::object_entry::after_groups(src, s, h.inner, &entry, mods),
        Target::ClassElement => super::class_element::after_groups(s, h.inner, h.saved, mods),
        Target::ClassExpression => {
            super::class_definition::after_groups(src, s, h.inner, h.saved, mods)
        }
    }
}

fn keywords(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    pos: usize,
    front: Option<Items>,
) -> Step {
    let words = match read_modifier_list(src, state, head.at(pos)) {
        Ok(words) => words,
        Err(ParseError::Miss) => return complete(src, state, head, front),
        Err(e) => return failed(e),
    };
    let seen = groups_static::contains(state, &words);
    let child = head.at(words.span.stop);
    let items = match front {
        Some(leading) => join(leading, &words),
        None => words,
    };
    Step::Call(
        Rule::Items(ItemsRule::DecoratorList),
        child,
        Frame::GroupTrailing(Box::new(Middle { head, items, seen })),
    )
}

pub(super) fn first(src: Input<'_, '_>, state: &mut Parser, head: Head, reply: Reply) -> Step {
    match reply {
        Ok(Value::Items(leading)) => keywords(src, state, head, leading.span.stop, Some(leading)),
        Err(StageError::Parse(ParseError::Miss)) => {
            let pos = head.inner.pos;
            keywords(src, state, head, pos, None)
        }
        Err(StageError::Pending(target)) => pending(state, head.saved, target),
        other => Step::Done(other),
    }
}

fn last(src: Input<'_, '_>, state: &mut Parser, head: Head, items: Items) -> Step {
    let child = head.at(items.span.stop);
    let all = match read_modifier_list(src, state, child) {
        Ok(words) => join(items, &words),
        Err(ParseError::Miss) => items,
        Err(e) => return failed(e),
    };
    complete(src, state, head, Some(all))
}

pub(super) fn trailing(
    src: Input<'_, '_>,
    state: &mut Parser,
    middle: Middle,
    reply: Reply,
) -> Step {
    let head = middle.head;
    let more = match reply {
        Ok(Value::Items(more)) => more,
        Err(StageError::Parse(ParseError::Miss)) => {
            return complete(src, state, head, Some(middle.items));
        }
        Err(StageError::Pending(target)) => return pending(state, head.saved, target),
        other => return Step::Done(other),
    };
    let child = head.at(more.span.stop);
    let prefix = join(middle.items, &more);
    let items = match read_modifier_rest(src, state, child, prefix) {
        Ok(items) => items,
        Err(e) => return failed(e),
    };
    if middle.seen {
        complete(src, state, head, Some(items))
    } else {
        last(src, state, head, items)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{probe_incremental, suspend_declaration};
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule, TokenKind};

    const PARAMETER: Rule = Rule::Node(NodeRule::Parameter);

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context {
                parameter_outer_await: true,
                ..Context::root()
            },
        }
    }

    #[test]
    fn groups_share_one_static_budget_and_only_modifiers_use_outer_await() {
        for (src, stop) in [
            (" @a export @b readonly static x", "x"),
            (" @a static export @b readonly static x", "static"),
        ] {
            let mut s = Parser::empty(Mode::Ts);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut s, request(), PARAMETER)
            else {
                panic!("expected a parameter");
            };
            let node = s.node(n.id).unwrap();
            let Kind::Parameter {
                modifiers: Some(ref mods),
                name,
                ..
            } = node.kind
            else {
                panic!("expected modifier groups");
            };
            assert_eq!(n.span.start, 1);
            assert!(!node.context.await_context);
            assert_eq!(mods.span.start, 0);
            assert_eq!(mods.values.len(), 5);
            let mut end = 0;
            let mut statics = 0;
            for &id in &mods.values {
                let item = s.node(id).unwrap();
                assert!(item.context.await_context);
                assert!(item.span.start >= end);
                end = item.span.stop;
                statics += usize::from(matches!(item.kind, Kind::Modifier(TokenKind::KwStatic)));
            }
            assert_eq!(statics, 1);
            assert_eq!(end, mods.span.stop);
            let name = s.node(name).unwrap();
            assert!(!name.context.await_context);
            assert_eq!(&src[name.span.start..n.span.stop], stop);
        }
    }

    #[test]
    fn a_pending_second_group_rewinds_the_leading_decorators_and_keywords() {
        let src = b"x @a export @f(z => {class C{}}) y";
        let mut s = Parser::empty(Mode::Tsx);
        let id = Rule::Node(NodeRule::BindingIdentifier);
        assert!(probe_incremental(src, &mut s, request(), id).is_ok());
        let q = Request {
            pos: 1,
            ..request()
        };
        assert!(matches!(
            suspend_declaration(src, &mut s, q, PARAMETER),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(s.log.checkpoint(), 1);
        assert!(s.log.token(1).is_none());
    }

    #[test]
    fn a_modified_this_is_rejected_after_the_child_except_in_type_probes() {
        let mut s = Parser::empty(Mode::Ts);
        let src = b"  @a public this";
        assert!(matches!(
            probe_incremental(src, &mut s, request(), PARAMETER),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 0 }))
        ));
        let mut q = request();
        q.context.type_probe = true;
        let Ok(Value::Node(n)) = probe_incremental(src, &mut s, q, PARAMETER) else {
            panic!("expected modified this");
        };
        assert_eq!((n.span.start, n.span.stop), (2, src.len()));
        let Kind::ModifiedParameter {
            ref modifiers,
            value,
        } = s.node(n.id).unwrap().kind
        else {
            panic!("expected modifiers");
        };
        assert_eq!(modifiers.values.len(), 2);
        let child = s.node(value).unwrap();
        assert_eq!(child.span.start, 12);
        assert!(matches!(child.kind, Kind::ThisParameter { .. }));
    }

    #[test]
    fn invalid_formal_lead_points_to_the_next_token_except_at_eof() {
        for (text, byte) in [("@a  ", 2), ("@a  )", 4), ("@a /*π*/ ,", 10)] {
            let mut s = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut s, request(), PARAMETER),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == byte
            ));
        }
    }
}
