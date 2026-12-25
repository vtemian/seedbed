use super::{Frame, MemberFrame, Reply, Step, TypeFrame, chain, failed, pending};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Kind, Node, Parsed, Parser, Request};
use crate::parser::keyword_head::property_or_eof;
use crate::parser::named::property_word;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{ChainRule, DelimitedRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Mode, TokenKind};
use alloc::boxed::Box;

#[derive(Clone, Copy)]
pub(super) enum Owner {
    Member,
    Left,
}

#[derive(Clone, Copy)]
pub(super) struct Head {
    owner: Owner,
    saved: usize,
    inner: Request,
}

#[derive(Clone, Copy)]
pub(super) enum Choice {
    Super,
    Import,
    Meta,
    Primary,
}

#[derive(Clone, Copy)]
pub(super) struct Prefix {
    head: Head,
    left: Parsed,
}

fn candidate(head: Head, choice: Choice) -> Step {
    let target = match choice {
        Choice::Super => NodeRule::SuperExpression,
        Choice::Import => NodeRule::ImportHead,
        Choice::Meta => NodeRule::MetaProperty,
        Choice::Primary => NodeRule::PrimaryExpression,
    };
    Step::Call(
        Rule::Node(target),
        head.inner,
        Frame::Members(MemberFrame::Head(head, choice)),
    )
}

pub(super) fn start(state: &Parser, inner: Request, owner: Owner) -> Step {
    let head = Head {
        owner,
        saved: state.log.checkpoint(),
        inner,
    };
    match owner {
        Owner::Member => candidate(head, Choice::Primary),
        Owner::Left => candidate(head, Choice::Super),
    }
}

fn retry(src: Input<'_, '_>, mode: Mode, head: Head, choice: Choice) -> Step {
    match choice {
        Choice::Super => candidate(head, Choice::Import),
        Choice::Import => {
            let item = match scan(src, head.inner.pos, Goal::Normal, mode) {
                Ok(t) => t,
                Err(e) => return failed(ParseError::Lexical(e)),
            };
            if item.kind == TokenKind::KwImport {
                candidate(head, Choice::Meta)
            } else {
                candidate(head, Choice::Primary)
            }
        }
        Choice::Meta => candidate(head, Choice::Primary),
        Choice::Primary => failed(ParseError::Miss),
    }
}

fn request(prefix: Prefix) -> Request {
    Request {
        pos: prefix.left.span.stop,
        ..prefix.head.inner
    }
}

fn tag(prefix: Prefix) -> Step {
    Step::Call(
        Rule::Node(NodeRule::TaggedTemplate),
        request(prefix),
        Frame::Members(MemberFrame::Tag(prefix)),
    )
}

fn property(src: Input<'_, '_>, state: &Parser, prefix: Prefix, pos: usize) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if !property_or_eof(item.kind) {
        return failed(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    Step::Call(
        Rule::Node(NodeRule::PropertyAccess),
        Request {
            pos,
            ..prefix.head.inner
        },
        Frame::Members(MemberFrame::Property(prefix, pos)),
    )
}

fn common(src: Input<'_, '_>, state: &mut Parser, prefix: Prefix) -> Step {
    let item = match scan(src, prefix.left.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::Dot {
        let pos = item.span.stop;
        if let Err(e) = state.log.push(item) {
            return failed(e);
        }
        return property(src, state, prefix, pos);
    }
    if prefix.head.inner.context.decorator {
        return tag(prefix);
    }
    Step::Call(
        Rule::Node(NodeRule::ElementAccess),
        request(prefix),
        Frame::Members(MemberFrame::Element(prefix)),
    )
}

fn tail(src: Input<'_, '_>, state: &mut Parser, prefix: Prefix) -> Step {
    match prefix.head.owner {
        Owner::Member => common(src, state, prefix),
        Owner::Left => Step::Call(
            Rule::Delimited(DelimitedRule::Arguments),
            request(prefix),
            Frame::Members(MemberFrame::Call(prefix)),
        ),
    }
}

fn entered(src: Input<'_, '_>, state: &mut Parser, prefix: Prefix) -> Step {
    if matches!(prefix.head.owner, Owner::Left) {
        state.log.left();
    }
    tail(src, state, prefix)
}

pub(super) fn after_head(
    src: Input<'_, '_>,
    state: &mut Parser,
    head: Head,
    choice: Choice,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(left)) => entered(src, state, Prefix { head, left }),
        Err(StageError::Parse(ParseError::Miss)) => retry(src, state.mode, head, choice),
        other => Step::Done(other),
    }
}

fn append(src: Input<'_, '_>, state: &mut Parser, prefix: Prefix, stop: usize, kind: Kind) -> Step {
    let node = Node {
        span: Span {
            start: prefix.left.span.start,
            stop,
        },
        context: prefix.head.inner.context,
        kind,
    };
    match state.push(node) {
        Ok(left) => entered(src, state, Prefix { left, ..prefix }),
        Err(e) => failed(e),
    }
}

pub(super) fn after_call(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, args)) => append(
            src,
            state,
            prefix,
            span.stop,
            Kind::CallExpression(prefix.left.id, args),
        ),
        Err(StageError::Parse(ParseError::Miss)) => common(src, state, prefix),
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_property(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    offset: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Node(name)) => append(
            src,
            state,
            prefix,
            name.span.stop,
            Kind::PropertyAccessExpression {
                expression: prefix.left.id,
                name: name.id,
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset }),
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_element(
    src: Input<'_, '_>,
    state: &mut Parser,
    p: Prefix,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::At(index, stop)) => append(
            src,
            state,
            p,
            stop,
            Kind::ElementAccessExpression(p.left.id, index.id),
        ),
        Err(StageError::Parse(ParseError::Miss)) => tag(p),
        Err(StageError::Pending(target)) => pending(state, p.head.saved, target),
        other => Step::Done(other),
    }
}

fn non_null(src: Input<'_, '_>, state: &mut Parser, prefix: Prefix) -> Step {
    let item = match scan(src, prefix.left.span.stop, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind != TokenKind::Bang || item.preceding_line_break() {
        return Step::Call(
            Rule::Delimited(DelimitedRule::TypeArgumentsInExpression),
            request(prefix),
            Frame::Members(MemberFrame::Angle(prefix)),
        );
    }
    let stop = item.span.stop;
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    append(
        src,
        state,
        prefix,
        stop,
        Kind::NonNullExpression(prefix.left.id),
    )
}

pub(super) fn after_tag(src: Input<'_, '_>, state: &mut Parser, p: Prefix, reply: Reply) -> Step {
    match reply {
        Ok(Value::Node(tpl)) => append(
            src,
            state,
            p,
            tpl.span.stop,
            Kind::TaggedTemplateExpression(p.left.id, tpl.id),
        ),
        Err(StageError::Parse(ParseError::Miss)) => non_null(src, state, p),
        Err(StageError::Pending(target)) => pending(state, p.head.saved, target),
        other => Step::Done(other),
    }
}

enum Following {
    Absent,
    Property,
    Exhausted,
}

fn property_ahead(
    src: Input<'_, '_>,
    mode: Mode,
    depth: usize,
    pos: usize,
    question: bool,
) -> Following {
    if depth == 0 {
        return Following::Exhausted;
    }
    let Ok(name) = scan(src, pos, Goal::Normal, mode) else {
        return Following::Absent;
    };
    if depth == 1 {
        return Following::Exhausted;
    }
    if !property_word(name.kind) {
        return Following::Absent;
    }
    if name.preceding_line_break() {
        let Ok(next) = scan(src, name.span.stop, Goal::Normal, mode) else {
            return Following::Absent;
        };
        if !next.preceding_line_break() && property_word(next.kind) {
            return Following::Absent;
        }
    }
    if question && name.kind == TokenKind::PrivateIdentifier {
        return Following::Absent;
    }
    Following::Property
}

fn following(src: Input<'_, '_>, mode: Mode, depth: usize, owner: Owner, pos: usize) -> Following {
    let Ok(t) = scan(src, pos, Goal::Normal, mode) else {
        return Following::Absent;
    };
    if t.kind == TokenKind::Dot {
        return property_ahead(src, mode, depth, t.span.stop, false);
    }
    if matches!(owner, Owner::Left) && t.kind == TokenKind::QuestionDot {
        return property_ahead(src, mode, depth, t.span.stop, true);
    }
    Following::Absent
}

fn suffix(prefix: Prefix) -> Step {
    match prefix.head.owner {
        Owner::Member => Step::Done(Ok(Value::Node(prefix.left))),
        Owner::Left => Step::Call(
            Rule::Chain(ChainRule::OptionalChain),
            request(prefix),
            Frame::Members(MemberFrame::Chain(prefix)),
        ),
    }
}

fn preview(state: &Parser, prefix: Prefix) -> Step {
    if prefix.head.inner.context.type_probe {
        return suffix(prefix);
    }
    let mut child = request(prefix);
    child.context.type_probe = true;
    Step::Call(
        Rule::Delimited(DelimitedRule::TypeArgumentsInExpression),
        child,
        Frame::Types(Box::new(TypeFrame::MemberPreview(
            prefix,
            state.log.checkpoint(),
        ))),
    )
}

pub(super) fn after_preview(
    state: &mut Parser,
    prefix: Prefix,
    saved: usize,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(..)) => {
            state.log.rewind(saved);
            Step::Call(
                Rule::Delimited(DelimitedRule::TypeArguments),
                request(prefix),
                Frame::Types(Box::new(TypeFrame::MemberStrict(prefix, saved))),
            )
        }
        Err(StageError::Parse(
            ParseError::Miss | ParseError::SyntaxError { .. } | ParseError::Lexical(_),
        )) => {
            state.log.rewind(saved);
            suffix(prefix)
        }
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_strict(state: &mut Parser, prefix: Prefix, saved: usize, reply: Reply) -> Step {
    match reply {
        Ok(Value::Delimited(..)) | Err(StageError::Parse(ParseError::Miss)) => {
            state.log.rewind(saved);
            suffix(prefix)
        }
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_angle(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Delimited(span, types)) => {
            let check = following(
                src,
                state.mode,
                prefix.head.inner.depth,
                prefix.head.owner,
                span.stop,
            );
            match check {
                Following::Property => failed(ParseError::SyntaxError { offset: span.start }),
                Following::Exhausted => failed(ParseError::Exhausted),
                Following::Absent => append(
                    src,
                    state,
                    prefix,
                    span.stop,
                    Kind::ExpressionWithTypeArguments(prefix.left.id, types),
                ),
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => preview(state, prefix),
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn after_chain(
    src: Input<'_, '_>,
    state: &mut Parser,
    prefix: Prefix,
    reply: Reply,
) -> Step {
    match reply {
        Ok(Value::Chain(parts)) => {
            match chain::apply(state, prefix.head.inner.context, prefix.left, parts) {
                Ok(left) => entered(src, state, Prefix { left, ..prefix }),
                Err(e) => failed(e),
            }
        }
        Err(StageError::Parse(ParseError::Miss)) => Step::Done(Ok(Value::Node(prefix.left))),
        Err(StageError::Pending(target)) => pending(state, prefix.head.saved, target),
        other => Step::Done(other),
    }
}

#[cfg(test)]
mod tests {
    use core::mem::discriminant;

    use super::super::{Step, enter_plain as enter, probe_incremental, suspend_declaration};
    use crate::full::{Context, JsxEntry, Kind, Node, Parser, Request, StageError, Value};
    use crate::{
        AccessRule, ChainRule, Goal, LexError, Mode, NodeRule, ParseError, Rule, TokenKind,
    };

    const MEMBER: Rule = Rule::Node(NodeRule::MemberExpression);
    const LEFT: Rule = Rule::Node(NodeRule::LeftHandSide);
    const CHAIN: Rule = Rule::Chain(ChainRule::OptionalChain);

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context {
                yield_context: true,
                allow_in: false,
                jsx_entry: JsxEntry::Attribute,
                ..Context::root()
            },
        }
    }

    fn read<'a>(src: &[u8], state: &'a mut Parser, rule: Rule, depth: usize) -> &'a Node {
        let Ok(Value::Node(p)) = probe_incremental(src, state, request(depth), rule) else {
            panic!("expected an expression")
        };
        let root = state.node(p.id).unwrap();
        assert_eq!(
            (root.span.start, root.span.stop),
            (p.span.start, p.span.stop)
        );
        root
    }

    #[test]
    fn only_left_hand_sides_select_super_and_import_heads() {
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"super", &mut state, request(3), LEFT),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 5 }))
        ));
        let mut state = Parser::empty(Mode::Ts);
        let root = read(b"super", &mut state, MEMBER, 3);
        assert!(matches!(root.kind, Kind::SuperKeyword));
        for src in [b"import.meta".as_slice(), b"import(yield)"] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(src, &mut state, request(6), MEMBER),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
        let mut state = Parser::empty(Mode::Tsx);
        let root = read(b"import.meta.url", &mut state, LEFT, 6);
        let Kind::PropertyAccessExpression { expression, .. } = root.kind else {
            panic!("expected the property after import.meta")
        };
        assert!(matches!(
            state.node(expression).unwrap().kind,
            Kind::MetaProperty {
                keyword: TokenKind::KwImport,
                ..
            }
        ));
        let mut state = Parser::empty(Mode::Tsx);
        let root = read(b"import(yield)", &mut state, LEFT, 5);
        let Kind::CallExpression(head, _) = root.kind else {
            panic!("expected a dynamic import")
        };
        assert!(matches!(
            state.node(head).unwrap().kind,
            Kind::ImportKeyword
        ));
    }

    #[test]
    fn a_mixed_fold_uses_outer_cursors_and_scopes_only_the_children() {
        let src = b" f.#x[yield]!`a`(yield).z";
        let mut state = Parser::empty(Mode::Tsx);
        let root = read(src, &mut state, LEFT, 5);
        assert_eq!((root.span.start, root.span.stop), (1, src.len()));
        let Kind::PropertyAccessExpression { expression, .. } = root.kind else {
            panic!("expected final property")
        };
        let call = state.node(expression).unwrap();
        let Kind::CallExpression(tag, ref args) = call.kind else {
            panic!("expected a call")
        };
        assert_eq!(
            (args.span.start, args.span.stop, call.span.stop),
            (17, 22, 23)
        );
        let arg = state.node(args.values[0]).unwrap();
        assert!(arg.context.allow_in);
        let tagged = state.node(tag).unwrap();
        let Kind::TaggedTemplateExpression(bang, body) = tagged.kind else {
            panic!("expected a template")
        };
        assert_eq!(tagged.span.stop, 16);
        assert!(matches!(
            state.node(body).unwrap().kind,
            Kind::NoSubstitutionTemplateLiteral
        ));
        let asserted = state.node(bang).unwrap();
        let Kind::NonNullExpression(element) = asserted.kind else {
            panic!("expected a non-null assertion")
        };
        assert_eq!(asserted.span.stop, 13);
        let access = state.node(element).unwrap();
        let Kind::ElementAccessExpression(property, index) = access.kind else {
            panic!("expected a bracketed index")
        };
        let index = state.node(index).unwrap();
        assert_eq!(
            (index.span.start, index.span.stop, access.span.stop),
            (6, 11, 12)
        );
        assert!(index.context.allow_in);
        let field = state.node(property).unwrap();
        let Kind::PropertyAccessExpression { name, .. } = field.kind else {
            panic!("expected the private property")
        };
        assert_eq!(field.span.stop, 5);
        assert!(matches!(
            state.node(name).unwrap().kind,
            Kind::PrivateIdentifier
        ));
        for n in [field, access, asserted, tagged, call] {
            assert_eq!(n.span.start, 1);
            assert!(n.context.yield_context && !n.context.allow_in);
            assert!(matches!(n.context.jsx_entry, JsxEntry::Attribute));
        }
        assert_eq!(state.log.checkpoint(), 13);
        assert!(matches!(state.log.token(7).unwrap().goal, Goal::Normal));
    }

    #[test]
    fn member_leaves_call_and_optional_suffixes_for_the_enclosing_rule() {
        for text in ["f.x(yield)", "f.x?.y", "f.x\n!", "f.x /*\n*/ !"] {
            let mut state = Parser::empty(Mode::Ts);
            let root = read(text.as_bytes(), &mut state, MEMBER, 3);
            assert_eq!(root.span.stop, 3);
            assert!(matches!(root.kind, Kind::PropertyAccessExpression { .. }));
            assert_eq!(state.log.checkpoint(), 3);
        }
        let mut state = Parser::empty(Mode::Ts);
        let root = read(b"f!\n!", &mut state, LEFT, 3);
        assert!(matches!(root.kind, Kind::NonNullExpression(_)));
        assert_eq!(root.span.stop, 2);
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn decorator_context_vetoes_only_the_bracket_suffix() {
        for rule in [MEMBER, LEFT] {
            let mut state = Parser::empty(Mode::Ts);
            let mut q = request(5);
            q.context.decorator = true;
            let Ok(Value::Node(p)) = probe_incremental(b"f.x![yield]", &mut state, q, rule) else {
                panic!("expected a property and non-null assertion")
            };
            assert_eq!(p.span.stop, 4);
            let root = state.node(p.id).unwrap();
            assert!(root.context.decorator);
            assert!(matches!(root.kind, Kind::NonNullExpression(_)));
            assert_eq!(state.log.checkpoint(), 4);
        }
    }

    #[test]
    fn required_properties_distinguish_lookahead_and_cut_boundaries() {
        for (src, at) in [("f. /*π*/ +x", 10), ("f.   ", 2), ("f.\nx in y", 2)] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, request(4), LEFT),
                Err(StageError::Parse(ParseError::SyntaxError { offset })) if offset == at
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"f./*", &mut state, request(3), MEMBER),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 4 }
            )))
        ));
        let mut state = Parser::empty(Mode::Ts);
        let root = read(b"f.\nx", &mut state, MEMBER, 3);
        assert_eq!(root.span.stop, 4);
        assert_eq!(state.log.checkpoint(), 3);
    }

    #[test]
    fn optional_chain_records_only_a_matched_question_dot_before_its_suffix() {
        let mut state = Parser::empty(Mode::Tsx);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(0), CHAIN),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(1), CHAIN),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { offset: 2 }
            )))
        ));
        for text in ["", "?", ".", "?.3"] {
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, request(1), CHAIN),
                Err(StageError::Parse(ParseError::Miss))
            ));
        }
        assert!(matches!(
            probe_incremental(b"?.", &mut state, request(1), CHAIN),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        let src = b" ?. /*";
        let mut state = Parser::empty(Mode::Tsx);
        let target = Rule::Access(AccessRule::OptionalSuffix);
        let Step::Call(Rule::Access(AccessRule::OptionalSuffix), child, _) =
            enter(src, &mut state, request(2), CHAIN)
        else {
            panic!("expected an optional suffix request")
        };
        assert_eq!((child.pos, child.depth), (3, 1));
        assert!(child.context.yield_context && !child.context.allow_in);
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            state.log.token(0).unwrap().kind,
            TokenKind::QuestionDot
        ));
        for (rule, pos) in [(CHAIN, 0), (target, child.pos)] {
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(3);
            q.pos = pos;
            assert!(matches!(
                probe_incremental(src, &mut state, q, rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 6 }
                )))
            ));
        }
    }

    #[test]
    fn complete_suffixes_retain_the_index_template_and_empty_arguments() {
        for (text, rule, tokens) in [
            ("f.x![x]", MEMBER, 7),
            ("f.x`a${x}`", LEFT, 6),
            ("f(yield).y()", LEFT, 8),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = text.as_bytes();
            let Ok(Value::Node(p)) = probe_incremental(src, &mut state, request(32), rule) else {
                panic!("expected a member or call")
            };
            let root = state.node(p.id).unwrap();
            assert_eq!(root.span.stop, text.len());
            if let Kind::ElementAccessExpression(_, index) = &root.kind {
                assert!(matches!(state.node(*index).unwrap().kind, Kind::Identifier));
            } else if let Kind::TaggedTemplateExpression(_, tag) = &root.kind {
                assert!(matches!(
                    state.node(*tag).unwrap().kind,
                    Kind::TemplateExpression(..)
                ));
            } else {
                assert!(
                    matches!(&root.kind, Kind::CallExpression(_, items) if items.values.is_empty())
                );
            }
            assert_eq!(state.log.checkpoint(), tokens);
        }
    }

    fn check_instantiation(mode: Mode) {
        let mut state = Parser::empty(mode);
        let f = read(b" f <number,>(x)", &mut state, MEMBER, 64);
        let Kind::ExpressionWithTypeArguments(head, ref types) = f.kind else {
            panic!("expected an instantiation")
        };
        assert_eq!((f.span.start, f.span.stop), (1, 12));
        assert_eq!((types.span.start, types.span.stop), (4, 11));
        assert!(types.trailing_comma);
        assert_eq!(types.values.len(), 1);
        assert!(matches!(state.node(head).unwrap().kind, Kind::Identifier));
        assert_eq!(state.log.checkpoint(), 5);
        assert!(matches!(
            state.log.token(1).unwrap().goal,
            Goal::TypeDelimiter
        ));
        assert!(matches!(state.log.token(4).unwrap().goal, Goal::Normal));
        for (text, count) in [
            ("f<>()", 0),
            ("f<number>(x)", 1),
            ("f<number>`x`", 1),
            ("new C<number, string>()", 2),
        ] {
            let mut state = Parser::empty(mode);
            let root = read(text.as_bytes(), &mut state, LEFT, 64);
            assert_eq!(root.span.stop, text.len());
            let (Kind::CallExpression(i, _)
            | Kind::TaggedTemplateExpression(i, _)
            | Kind::NewExpression(i, Some(_))) = root.kind
            else {
                panic!("missing continuation for {text}")
            };
            let target = state.node(i).unwrap();
            assert!(
                matches!(&target.kind, Kind::ExpressionWithTypeArguments(_, types)
                    if types.values.len() == count)
            );
        }
    }

    #[test]
    fn instantiation_commits_the_angles_before_a_call_tag_or_constructor() {
        check_instantiation(Mode::Ts);
        check_instantiation(Mode::Tsx);
    }

    #[test]
    fn instantiation_rejects_a_property_at_the_opening_angle() {
        for (text, rule, offset) in [
            ("f<number>.x", MEMBER, 1),
            ("f  <number>.#x", LEFT, 3),
            ("f<number>?.x", LEFT, 1),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(text.as_bytes(), &mut state, request(64), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: at })) if at == offset
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert_eq!(read(b"f<number>?.x", &mut state, MEMBER, 64).span.stop, 9);
        assert_eq!(state.log.checkpoint(), 4);
        assert!(matches!(
            probe_incremental(b"f<number>?.#x", &mut state, request(64), LEFT),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 11 }))
        ));
    }

    #[test]
    fn probing_angles_preserves_the_prefix_and_replays_committed_diagnostics() {
        for rule in [MEMBER, LEFT] {
            for text in ["f<number>+x", "f<,>+x", "f < number", "f << x"] {
                let mut state = Parser::empty(Mode::Ts);
                let root = read(text.as_bytes(), &mut state, rule, 64);
                assert!(matches!(root.kind, Kind::Identifier));
                assert_eq!(state.log.checkpoint(), 1);
                assert!(state.log.token(1).is_none());
            }
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(b"f<,>(x)", &mut state, request(64), rule),
                Err(StageError::Parse(ParseError::SyntaxError { offset: 2 }))
            ));
            let mut state = Parser::empty(Mode::Tsx);
            let mut q = request(64);
            q.context.type_probe = true;
            let Ok(Value::Node(hit)) = probe_incremental(b"f<,>(x)", &mut state, q, rule) else {
                panic!("expected a missing type in a probe")
            };
            assert_eq!(
                hit.span.stop,
                if matches!(rule, Rule::Node(NodeRule::LeftHandSide)) {
                    7
                } else {
                    4
                }
            );
            assert_eq!(state.log.checkpoint(), hit.span.stop);
        }
    }

    #[test]
    fn pending_suffixes_restore_the_preexisting_prefix() {
        for (text, rule, expected) in [
            (
                "p f.x[yield].y<{[K in T]: U; get x(){class C{}}}>",
                MEMBER,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p f.x![x=>{class C{}}]",
                MEMBER,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p f.x`a${x=>{class C{}}}`",
                LEFT,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p f(yield).y(x=>{class C{}})",
                LEFT,
                NodeRule::ExportedDeclaration,
            ),
            (
                "p f(yield)<number, {[K in T]: U; get x(){class C{}}}>",
                LEFT,
                NodeRule::ExportedDeclaration,
            ),
        ] {
            let src = text.as_bytes();
            let mut state = Parser::empty(Mode::Ts);
            let name = Rule::Node(NodeRule::IdentifierReference);
            assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
            let mut q = request(64);
            q.pos = 1;
            let Err(StageError::Pending(Rule::Node(target))) =
                suspend_declaration(src, &mut state, q, rule)
            else {
                panic!("expected an incomplete suffix")
            };
            assert_eq!(discriminant(&target), discriminant(&expected));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(1).is_none());
        }
        let src = b"p f.x(yield)!.y?.(z => {class C{}})";
        let mut state = Parser::empty(Mode::Ts);
        let name = Rule::Node(NodeRule::IdentifierReference);
        assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
        let mut q = request(64);
        q.pos = 1;
        assert!(matches!(
            suspend_declaration(src, &mut state, q, LEFT),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn flat_suffixes_reuse_the_head_depth() {
        let mut src = b"x".to_vec();
        for _ in 0..256 {
            src.extend_from_slice(b".y!");
        }
        for rule in [MEMBER, LEFT] {
            let mut state = Parser::empty(Mode::Ts);
            assert!(matches!(
                probe_incremental(&src, &mut state, request(2), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            let mut state = Parser::empty(Mode::Ts);
            let root = read(&src, &mut state, rule, 3);
            assert_eq!(root.span.stop, src.len());
            assert!(matches!(root.kind, Kind::NonNullExpression(_)));
            assert_eq!(state.log.checkpoint(), src.len());
        }
    }
}
