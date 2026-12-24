use super::super::file::FileKind;
use super::super::source_file::{SourceFile, parse_source_file};
use super::super::{DeclarationKind, ImportPhase};
use super::{
    Context, Cursor, Handle, Items, Kind, Node, NodeId, Parser, Span, Tag, Value, arena, child,
    field, header, items, next, virtual_header,
};
use crate::Mode;
use crate::token::TokenKind;
use alloc::vec;

fn start() -> Cursor {
    Cursor { slot: 0, item: 0 }
}

fn read(src: &[u8], kind: FileKind) -> SourceFile {
    let Ok(file) = parse_source_file(src, kind, 256) else {
        panic!("source file failed");
    };
    file
}

#[test]
fn empty_source_still_visits_eof_after_leading_trivia() {
    let file = read(b" /* tail */", FileKind::Dts);
    let source = header(&file, Handle::Source).unwrap();
    assert!(matches!(source.tag, Tag::SourceFile));
    assert!(source.flags.ambient);
    let xs = field(&file, Handle::Source, 0).unwrap();
    assert!(matches!(xs.value, Value::Many(Some(items)) if items.values.is_empty()));
    let edge = next(&file, Handle::Source, start()).unwrap();
    assert_eq!(edge.role.0, 1);
    let eof = header(&file, edge.child).unwrap();
    assert!(matches!(eof.tag, Tag::EndOfFileToken));
    assert!(eof.flags.ambient);
    assert_eq!(eof.span.start, file.span().stop);
    assert!(next(&file, edge.child, start()).is_none());
    assert!(next(&file, Handle::Source, edge.rest).is_none());
}

#[test]
fn enum_member_roles_do_not_depend_on_the_previous_sibling() {
    let file = read(b"enum E { #x, y, }", FileKind::Tsx);
    let entry = next(&file, Handle::Source, start()).unwrap();
    let parent = entry.child;
    let mods = field(&file, parent, 0).unwrap();
    assert!(matches!(mods.value, Value::Many(None)));
    let members = items(&file, parent, 2).unwrap();
    assert!(members.trailing_comma);
    assert!(items(&file, parent, 0).is_none());
    assert!(child(&file, parent, 2, 2).is_none());
    let name = next(&file, parent, start()).unwrap();
    assert_eq!(name.role.0, 4);
    let first = next(&file, parent, name.rest).unwrap();
    let second = next(&file, parent, first.rest).unwrap();
    assert_eq!((first.role.0, second.role.0), (8, 8));
    let a = next(&file, first.child, start()).unwrap();
    let b = next(&file, second.child, start()).unwrap();
    let direct = child(&file, second.child, 0, 0).unwrap();
    assert!(matches!(
        header(&file, direct).unwrap().tag,
        Tag::Identifier
    ));
    assert_eq!((a.role.0, b.role.0), (4, 4));
    let key = header(&file, a.child).unwrap();
    assert!(matches!(key.tag, Tag::PrivateIdentifier));
    assert_eq!((key.span.start, key.span.stop), (9, 11));
    assert!(matches!(
        header(&file, b.child).unwrap().tag,
        Tag::Identifier
    ));
    assert!(next(&file, a.child, start()).is_none());
    assert!(next(&file, first.child, a.rest).is_none());
    assert!(next(&file, parent, second.rest).is_none());
    let last = next(&file, Handle::Source, entry.rest).unwrap();
    assert!(matches!(last.child, Handle::Eof));
}

fn push(s: &mut Parser, kind: Kind, start: usize, active: bool) -> NodeId {
    let mut context = Context::root();
    context.await_context = active;
    let Ok(item) = s.push(Node {
        span: Span { start, stop: 20 },
        context,
        kind,
    }) else {
        panic!("arena allocation failed");
    };
    item.id
}

fn wrap(s: &mut Parser, child: NodeId, key: NodeId, start: usize) -> NodeId {
    let modifiers = Items {
        span: Span { start, stop: 9 },
        values: vec![key],
        trailing_comma: false,
    };
    push(
        s,
        Kind::ModifiedParameter {
            modifiers,
            value: child,
        },
        start,
        false,
    )
}

#[test]
fn replacing_modifiers_keeps_the_inner_virtual_name_and_type() {
    let mut s = Parser::empty(Mode::Ts);
    let old = push(&mut s, Kind::Identifier, 5, false);
    let new = push(&mut s, Kind::Identifier, 0, false);
    let ty = push(&mut s, Kind::Identifier, 16, false);
    let base = push(
        &mut s,
        Kind::ThisParameter {
            name_stop: 14,
            ty: Some(ty),
        },
        10,
        true,
    );
    let inner = wrap(&mut s, base, old, 5);
    let outer = wrap(&mut s, inner, new, 0);
    let mods = arena(&s, outer, 0).unwrap();
    assert!(matches!(mods.value, Value::Many(Some(ms)) if ms.values[0].0 == new.0));
    let name = arena(&s, outer, 2).unwrap();
    let Value::One(Some(Handle::Virtual { owner, part })) = name.value else {
        panic!("expected virtual name");
    };
    assert_eq!(owner.0, base.0);
    let info = virtual_header(s.node(owner).unwrap(), part).unwrap();
    assert_eq!((info.span.start, info.span.stop), (10, 14));
    assert!(info.flags.await_context);
    assert!(matches!(info.tag, Tag::Identifier));
    let ann = arena(&s, outer, 4).unwrap();
    assert!(matches!(ann.value, Value::One(Some(Handle::Arena(id))) if id.0 == ty.0));
    assert!(arena(&s, outer, 6).is_none());
}

fn expression(file: &SourceFile, index: usize) -> Handle {
    let statement = child(file, Handle::Source, 0, index).unwrap();
    child(file, statement, 0, 0).unwrap()
}

#[test]
fn generic_call_and_optional_call_select_the_right_target() {
    let file = read(b"f<T>(x); f?.<U>(y);", FileKind::Ts);
    for i in 0..2 {
        let call = expression(&file, i);
        let h = header(&file, call).unwrap();
        assert!(matches!(h.tag, Tag::CallExpression));
        assert_eq!(h.flags.optional_chain, i == 1);
        let expr = child(&file, call, 0, 0).unwrap();
        assert!(matches!(header(&file, expr).unwrap().tag, Tag::Identifier));
        assert_eq!(child(&file, call, 1, 0).is_some(), i == 1);
        assert_eq!(items(&file, call, 2).unwrap().count, 1);
        assert_eq!(items(&file, call, 3).unwrap().count, 1);
        assert!(child(&file, call, 2, 1).is_none());
    }
}

#[test]
fn new_arguments_distinguish_absent_and_empty() {
    let file = read(b"new F; new F();", FileKind::Ts);
    assert!(items(&file, expression(&file, 0), 2).is_none());
    let args = items(&file, expression(&file, 1), 2).unwrap();
    assert_eq!(args.count, 0);
    assert_eq!(args.span.start, args.span.stop);
    assert!(!args.trailing_comma);
}

#[test]
fn arrow_parameter_and_modifier_have_distinct_singleton_ranges() {
    let file = read(b"async x => x;", FileKind::Tsx);
    let arrow = expression(&file, 0);
    let mods = items(&file, arrow, 0).unwrap();
    assert_eq!((mods.count, mods.span.start, mods.span.stop), (1, 0, 5));
    let params = items(&file, arrow, 2).unwrap();
    assert_eq!(
        (params.count, params.span.start, params.span.stop),
        (1, 5, 7)
    );
    assert!(child(&file, arrow, 2, 1).is_none());
    let param = child(&file, arrow, 2, 0).unwrap();
    assert!(matches!(header(&file, param).unwrap().tag, Tag::Parameter));
    assert!(matches!(
        field(&file, arrow, 6).unwrap().value,
        Value::Derived
    ));
    assert!(next(&file, arrow, Cursor { slot: 6, item: 0 }).is_none());
}

#[test]
fn declared_property_preserves_ambient_modifier_and_virtual_question() {
    let file = read(b"class C { declare x?: number; }", FileKind::Ts);
    let class = child(&file, Handle::Source, 0, 0).unwrap();
    let property = child(&file, class, 4, 0).unwrap();
    let h = header(&file, property).unwrap();
    assert!(matches!(h.tag, Tag::PropertyDeclaration));
    assert_eq!(h.span.start, 10);
    let keyword = child(&file, property, 0, 0).unwrap();
    assert!(matches!(keyword, Handle::Virtual { part: 1, .. }));
    let first = header(&file, keyword).unwrap();
    assert!(matches!(first.tag, Tag::DeclareKeyword));
    assert!(first.flags.ambient);
    let question = child(&file, property, 2, 0).unwrap();
    let token = header(&file, question).unwrap();
    assert!(matches!(token.tag, Tag::QuestionToken));
    assert_eq!((token.span.start, token.span.stop), (19, 20));
    assert!(next(&file, question, start()).is_none());
}

#[test]
fn heritage_wrapper_is_absorbed_without_making_an_empty_type_list() {
    let mut s = Parser::empty(Mode::Ts);
    let head = push(&mut s, Kind::Identifier, 0, false);
    let typed = push(&mut s, Kind::HeritageBase(head), 0, false);
    let call = push(&mut s, Kind::NewExpression(typed, None), 0, false);
    let first = arena(&s, call, 0).unwrap();
    assert!(matches!(first.value, Value::One(Some(Handle::Arena(id))) if id.0 == head.0));
    assert!(matches!(
        arena(&s, call, 1).unwrap().value,
        Value::Many(None)
    ));
}

#[test]
fn invalid_wrapper_does_not_create_an_arena_cycle() {
    let mut s = Parser::empty(Mode::Ts);
    let id = push(&mut s, Kind::LoopDeclarations(NodeId(0)), 0, false);
    assert!(arena(&s, id, 0).is_none());
    assert!(super::part::arena_header(&s, id, false).is_none());
}

#[test]
fn scalar_selectors_and_derived_slots_do_not_create_children() {
    let file = read(b"let key: string = a + b;", FileKind::Ts);
    let stmt = child(&file, Handle::Source, 0, 0).unwrap();
    let list = child(&file, stmt, 1, 0).unwrap();
    let flags = header(&file, list).unwrap().flags;
    assert!(matches!(flags.declaration, Some(DeclarationKind::Let)));
    assert!(!flags.missing);
    let decl = child(&file, list, 0, 0).unwrap();
    let ty = child(&file, decl, 2, 0).unwrap();
    assert!(matches!(header(&file, ty).unwrap().tag, Tag::StringKeyword));
    let binary = child(&file, decl, 3, 0).unwrap();
    let op = child(&file, binary, 1, 0).unwrap();
    assert!(matches!(header(&file, op).unwrap().tag, Tag::PlusToken));
    assert!(field(&file, op, 0).is_none());
    let key = child(&file, decl, 0, 0).unwrap();
    assert!(matches!(
        field(&file, key, 0).unwrap().value,
        Value::Derived
    ));
    assert!(next(&file, key, start()).is_none());
}

#[test]
fn import_phase_projects_as_two_independent_scalars() {
    for (phase, typed, token) in [
        (ImportPhase::TypeOnly, true, Some(TokenKind::KwType)),
        (ImportPhase::Deferred, false, Some(TokenKind::KwDefer)),
        (ImportPhase::Ordinary, false, None),
    ] {
        let clause = Node {
            span: Span { start: 0, stop: 0 },
            context: Context::root(),
            kind: Kind::ImportClause {
                phase,
                name: None,
                named_bindings: None,
            },
        };
        let flag = super::direct(&clause, NodeId(0), 0).unwrap();
        assert!(matches!(flag.value, Value::Flag(b) if b == typed));
        let phase = super::direct(&clause, NodeId(0), 1).unwrap();
        let Value::Token(actual) = phase.value else {
            panic!("expected an import phase");
        };
        assert!(actual == token);
        assert!(super::direct(&clause, NodeId(0), 4).is_none());
    }
}
