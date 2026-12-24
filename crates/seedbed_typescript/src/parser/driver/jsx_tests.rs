use super::{Step, enter_plain as enter, probe_incremental, resume_plain as resume};
use crate::full::{Context, JsxEntry, Kind, Parsed, Parser, Request, StageError, Value};
use crate::{Goal, ItemsRule, Mode, NodeRule, ParseError, Rule};

fn request(depth: usize) -> Request {
    Request {
        pos: 0,
        depth,
        context: Context::root(),
    }
}

fn node(src: &[u8], s: &mut Parser, rule: NodeRule) -> Parsed {
    let Ok(Value::Node(n)) = probe_incremental(src, s, request(128), Rule::Node(rule)) else {
        panic!("expected JSX")
    };
    n
}

#[test]
fn same_closer_blames_different_tags_under_different_parents() {
    for (src, expected) in [
        ("<A><B></A>", 4),
        ("<C><B></A>", 8),
        ("<a><B></A>", 8),
        ("<UI.A><B></UI.A>", 7),
        ("<UI.A><B></UI:A>", 11),
        ("<UI:A><B></UI:A>", 7),
        ("<A><B/>", 1),
        (" <A>", 2),
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let got = probe_incremental(
            src.as_bytes(),
            &mut s,
            request(128),
            Rule::Node(NodeRule::JsxElement),
        );
        assert!(
            matches!(got, Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected),
            "{src}"
        );
    }
}

#[test]
fn opener_keeps_type_arguments_and_attribute_goals() {
    let src = b"<ns:A<number> enabled ns:x='v' p={x} {...props}/>";
    let mut s = Parser::empty(Mode::Tsx);
    let n = node(src, &mut s, NodeRule::JsxSelfClosingElement);
    assert_eq!(n.span.stop, src.len());
    let Kind::JsxSelfClosingElement(_, Some(ref types), attrs) = s.node(n.id).unwrap().kind else {
        panic!("expected type arguments")
    };
    assert_eq!(types.values.len(), 1);
    let Kind::JsxAttributes(ref xs) = s.node(attrs).unwrap().kind else {
        panic!("expected attributes")
    };
    assert_eq!(xs.values.len(), 4);
    assert!(
        (0..s.log.checkpoint()).any(|i| matches!(s.log.token(i).unwrap().goal, Goal::JsxAttribute))
    );
    assert!(matches!(
        s.log.token(s.log.checkpoint() - 1).unwrap().goal,
        Goal::JsxTag
    ));
}

#[test]
fn nested_entries_return_to_the_enclosing_goal() {
    for src in [
        "<A><A></A></A>",
        "<A x=<B/> y=<>hi</> />",
        "<><A/> λ \n {...xs}{ /*...*/ }</>",
        "<A><>x{a,b}</><ns:B/></A>",
        "<A p='\\n' q= '\\n'/>",
    ] {
        let mut s = Parser::empty(Mode::Tsx);
        let n = node(src.as_bytes(), &mut s, NodeRule::UpdateExpression);
        assert_eq!(n.span.stop, src.len(), "{src}");
    }
    let mut s = Parser::empty(Mode::Tsx);
    let n = node(b"<A/>===x", &mut s, NodeRule::UpdateExpression);
    assert_eq!(n.span.stop, 4);
    assert!(matches!(s.log.token(3).unwrap().goal, Goal::JsxTag));
    let mut s = Parser::empty(Mode::Tsx);
    assert!(matches!(
        probe_incremental(
            b"<A/> <B/>",
            &mut s,
            request(128),
            Rule::Node(NodeRule::UpdateExpression)
        ),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 0 }))
    ));
}

#[test]
fn speculative_single_and_child_forms_restore_the_live_prefix() {
    let mut s = Parser::empty(Mode::Tsx);
    let src = b"<A/><B>";
    let n = node(src, &mut s, NodeRule::JsxSelfClosingElement);
    let mut q = request(128);
    q.pos = n.span.stop;
    let saved = s.log.checkpoint();
    assert!(matches!(
        probe_incremental(src, &mut s, q, Rule::Node(NodeRule::JsxSelfClosingElement)),
        Err(StageError::Parse(ParseError::Miss))
    ));
    assert_eq!(s.log.checkpoint(), saved);
    assert!(s.log.token(saved).is_none());
    q.context.jsx_entry = JsxEntry::Child;
    q.depth = 1;
    for (input, owner) in [
        (b"<A/>{x}".as_slice(), NodeRule::JsxSpreadChild),
        (b"<A/>{...x}", NodeRule::JsxExpression),
    ] {
        assert!(matches!(
            probe_incremental(input, &mut s, q, Rule::Node(owner)),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(s.log.checkpoint(), saved);
    }
}

#[test]
fn mode_guard_precedes_scanning_and_exhaustion_precedes_guard() {
    let mut ts = Parser::empty(Mode::Ts);
    for rule in [
        Rule::Node(NodeRule::JsxElement),
        Rule::Node(NodeRule::JsxAttributeValue),
        Rule::Items(ItemsRule::JsxChildren),
    ] {
        assert!(matches!(
            probe_incremental(b"/*", &mut ts, request(0), rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut ts, request(1), rule),
            Err(StageError::Parse(ParseError::Miss))
        ));
    }
    let mut tsx = Parser::empty(Mode::Tsx);
    let mut q = request(1);
    q.context.jsx_entry = JsxEntry::Child;
    assert!(matches!(
        probe_incremental(b"text<", &mut tsx, q, Rule::Node(NodeRule::JsxChild)),
        Ok(Value::Node(n)) if n.span.stop == 4
    ));
    assert!(matches!(tsx.log.token(0).unwrap().goal, Goal::JsxChild));
}

#[test]
fn direct_child_keeps_the_parent_name_from_the_same_arena() {
    for (input, expected) in [("A<B></A>", 2), ("C<B></A>", 6)] {
        let src = input.as_bytes();
        let mut s = Parser::empty(Mode::Tsx);
        let tag = node(src, &mut s, NodeRule::JsxTagName);
        assert_eq!(tag.span.stop, 1);
        let mut q = request(64);
        q.context.jsx_entry = JsxEntry::Parent(tag.id);
        q.pos = tag.span.stop;
        let got = probe_incremental(src, &mut s, q, Rule::Node(NodeRule::JsxChild));
        assert!(
            matches!(got, Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == expected)
        );
    }
}

#[test]
fn pending_child_drops_the_opener_and_keeps_the_previous_root() {
    let src = b"<P/><A>text</A>";
    let mut s = Parser::empty(Mode::Tsx);
    let first = node(src, &mut s, NodeRule::JsxElement);
    let saved = s.log.checkpoint();
    let mut q = request(64);
    q.pos = first.span.stop;
    let Step::Call(rule, inner, frame) = enter(src, &mut s, q, Rule::Node(NodeRule::JsxElement))
    else {
        panic!("expected opening")
    };
    let reply = probe_incremental(src, &mut s, inner, rule);
    let Step::Call(Rule::Items(ItemsRule::JsxChildren), next, frame) =
        resume(src, &mut s, frame, reply)
    else {
        panic!("expected child list")
    };
    assert_eq!((next.pos, next.depth), (7, 63));
    assert!(matches!(next.context.jsx_entry, JsxEntry::Parent(_)));
    assert!(s.log.checkpoint() > saved);
    let pending = Err(StageError::Pending(Rule::Node(NodeRule::ClassExpression)));
    assert!(matches!(
        resume(src, &mut s, frame, pending),
        Step::Done(Err(StageError::Pending(Rule::Node(
            NodeRule::ClassExpression
        ))))
    ));
    assert_eq!(s.log.checkpoint(), saved);
    assert!(s.log.token(saved).is_none());
}
