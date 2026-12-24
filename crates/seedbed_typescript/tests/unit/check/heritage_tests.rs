use super::marks;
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
fn heritage_clauses_remember_only_the_earlier_siblings() {
    rejection(
        "class C extends A extends B {}",
        "extends",
        marks::emit_repeat_extends,
    );
    rejection(
        "class C implements I extends B {}",
        "extends",
        marks::emit_late_extends,
    );
    rejection(
        "class C implements A implements B {}",
        "implements",
        marks::emit_repeat_implements,
    );
    rejection(
        "interface I implements J {}",
        "implements",
        marks::emit_interface_implements,
    );
    rejection(
        "interface I extends J extends K {}",
        "extends",
        marks::emit_repeat_extends,
    );
}

#[test]
fn clause_diagnostics_keep_token_and_inner_list_spans() {
    rejection(
        "class C extends A, /*🎲*/ ns.B<T> {}",
        "ns",
        marks::emit_multiple_bases,
    );
    rejection(
        "class C implements I, /*π*/ {}",
        ",",
        marks::emit_trailing_comma,
    );
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(b"class C extends {}", kind, 256, 64) else {
            panic!("expected empty heritage");
        };
        assert_eq!(
            hit.priority,
            marks::emit_empty(Span {
                start: 15,
                stop: 15
            })
            .priority
        );
        assert_eq!((hit.span.start, hit.span.stop), (15, 15));
    }
}

#[test]
fn class_extends_is_distinct_from_an_entity_name_position() {
    rejection(
        "class C implements factory()<T> {}",
        "factory()",
        marks::emit_implements_name,
    );
    rejection(
        "interface I extends ns[J]<T> {}",
        "ns[J]",
        marks::emit_extends_name,
    );
    rejection(
        "interface I extends ns?.J {}",
        "ns?.J",
        marks::emit_extends_name,
    );
    rejection(
        "class C extends import<T> {}",
        "import<T>",
        marks::emit_invalid_import,
    );
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for text in [
            "class C extends factory()<T> implements ns.I<T>, J {}",
            "interface I extends ns.J, A.B.C<T> {}",
            "class D extends Base<T> {}",
        ] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok(), "{text}");
        }
    }
}
