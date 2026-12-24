use super::marks;
use crate::full::FileKind;
use crate::full::check_stack::Issue;
use crate::full::checked::{Error, read};
use crate::text::Span;

fn rejection(text: &str, part: &str, emit: fn(Span) -> Issue) {
    let start = text.find(part).unwrap();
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
fn placement_uses_the_owner_and_its_enclosing_class() {
    rejection("class C { m(@d x: number) {} }", "@", marks::emit_placement);
    rejection("class C { @d static {} }", "@", marks::emit_placement);
    rejection(
        "class C { @d declare x: number; }",
        "@",
        marks::emit_placement,
    );
    rejection(
        "abstract class C { @d abstract x: number; }",
        "@",
        marks::emit_placement,
    );
    rejection("class C { @d f(); f(){} }", "@", marks::emit_overload);
}

#[test]
fn the_export_boundary_uses_a_complete_decorator_span() {
    rejection("@a export @b class C{}", "@b", marks::emit_export_sides);
    rejection(
        "@a export default @b class C{}",
        "@b",
        marks::emit_export_sides,
    );
    rejection("export @d default class C{}", "@d", marks::emit_placement);
}

#[test]
fn grouping_changes_the_permitted_call_chain() {
    rejection("@d()() class C{}", "d()()", marks::emit_expression);
    rejection("@d().x class C{}", "d().x", marks::emit_expression);
    rejection("@d?.x class C{}", "d?.x", marks::emit_expression);
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for text in [
            "@a @b export class C {}",
            "export default @a @b class C {}",
            "@(d().x) class C {}",
            "@d.x() class C {}",
            "class C { @ns.d<T>() x:T }",
            "class C { f(); @d f(){} }",
        ] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok(), "{text}");
        }
    }
}
