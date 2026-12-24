use super::marks as method;
use crate::check::generator_check::marks as generator;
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
fn object_methods_check_the_first_modifier_and_the_last_scalar() {
    rejection("({public f(){}});", "public", method::emit_object_modifiers);
    rejection("({f?(){}});", "?", method::emit_optional);
    rejection("({f!(){}});", "!", method::emit_definite);
    rejection("({f();});", ";", method::emit_missing_body);
    rejection("({f():𝒙});", "𝒙", method::emit_missing_body);
    rejection("({*f();})", ";", method::emit_missing_body);
    rejection("({*f?(){}})", "?", method::emit_optional);
}

#[test]
fn class_and_object_owners_differ() {
    rejection(
        "abstract class C{abstract f(){}}",
        "f",
        method::emit_abstract_body,
    );
    rejection(
        "class C{*constructor(){}}",
        "constructor",
        method::emit_generator_name,
    );
    rejection(
        r"class C{*con\u0073tructor(){}}",
        r"con\u0073tructor",
        method::emit_generator_name,
    );
    rejection("declare function* f();", "*", generator::emit_ambient);
    rejection("declare class C{*g();}", "*", generator::emit_ambient);
    rejection(
        "function* f(); function* f(){}",
        "*",
        generator::emit_missing_body,
    );
    rejection("class C{*f(); *f(){}}", "*", generator::emit_missing_body);
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for accepted in [
            "({async *f(){}});",
            "({*constructor(){}});",
            "abstract class C{abstract f?();}",
            "class C{*g(){}}",
            "const h = function*() {}",
            "class C<T>{constructor(){}}",
        ] {
            assert!(
                read(accepted.as_bytes(), kind, 256, 64).is_ok(),
                "{accepted}"
            );
        }
    }
}
