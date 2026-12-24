use super::marks as generic;
use crate::check::angle_list::marks as angles;
use crate::check::reserved_type_name::marks as names;
use crate::full::FileKind;
use crate::full::check_stack::Issue;
use crate::full::checked::{Error, read};
use crate::text::Span;

fn rejection(text: &str, part: &str, emit: fn(Span) -> Issue) {
    let start = text.rfind(part).unwrap();
    let stop = start + part.len();
    let expected = emit(Span { start, stop });
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(text.as_bytes(), kind, 256, 64) else {
            panic!("expected rejection of {text}");
        };
        assert_eq!(hit.priority, expected.priority, "{text}");
        assert_eq!((hit.span.start, hit.span.stop), (start, stop), "{text}");
    }
}

#[test]
fn parameter_priority_is_local_to_one_parameter() {
    rejection(
        "type A<T=string,T extends U> = T;",
        "T extends U",
        generic::emit_required,
    );
    rejection("type A<T,U=string,T> = U;", "T", generic::emit_required);
    rejection("type A<T,T extends +1> = T;", "+", generic::emit_constraint);
    rejection(
        r"type A<unkn\u006fwn extends +1> = U;",
        r"unkn\u006fwn",
        generic::emit_reserved,
    );
    rejection(r"class C<T,\u0054> {}", r"\u0054", generic::emit_duplicate);
    rejection(
        r"type A<𝒙,\u{1D499}> = 0;",
        r"\u{1D499}",
        generic::emit_duplicate,
    );
}

#[test]
fn modifiers_use_the_parent_kind_and_prior_order() {
    rejection(
        "class C<readonly number>{}",
        "readonly",
        generic::emit_modifier,
    );
    rejection("function f<out T>(){}", "out", generic::emit_variance);
    rejection("interface I<const T>{}", "const", generic::emit_constant);
    rejection("class C<in out in T>{}", "in", generic::emit_repeated);
    rejection("class C<out out T>{}", "out", generic::emit_repeated);
    rejection("class C<out in T>{}", "in", generic::emit_order);
}

#[test]
fn reserved_declaration_checks_decode_escapes() {
    rejection("class any<>{}", "any", names::emit_class);
    rejection(r"enum sym\u0062ol {}", r"sym\u0062ol", names::emit_enum);
    rejection("interface string {}", "string", names::emit_interface);
    rejection(
        r"type und\u0065fined = 0;",
        r"und\u0065fined",
        names::emit_alias,
    );
}

#[test]
fn angles_rescan_only_the_empty_closer() {
    rejection(
        "class C< /*🍐*/ > {}",
        "< /*🍐*/ >",
        angles::emit_empty_parameters,
    );
    rejection("type X = Box<C<>>;", "<>", angles::emit_empty_arguments);
    rejection("f?.<T, /*🍐*/ >()", ",", angles::emit_trailing_arguments);
    rejection(
        "type X = typeof A<\n >;",
        "<\n >",
        angles::emit_empty_arguments,
    );
    let text = "<Box<T,>/>;";
    let Err(Error::Violation(hit)) = read(text.as_bytes(), FileKind::Tsx, 256, 64) else {
        panic!("missing JSX type argument comma");
    };
    assert_eq!(
        hit.priority,
        angles::emit_trailing_arguments(hit.span).priority
    );
    assert_eq!((hit.span.start, hit.span.stop), (6, 7));
}

#[test]
fn only_eligible_owners_and_prior_siblings_are_considered() {
    for text in [
        "class C<in out T>{m<T>(){}}",
        "function f<const T>(){}",
        "type Never<T, U=string> = T;",
        "interface I<> {}",
        "type A<> = T;",
        "class C<T,>{}",
        "type F<T> = T extends infer T ? T : never;",
    ] {
        for kind in [FileKind::Ts, FileKind::Tsx] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok(), "{text}");
        }
    }
}
