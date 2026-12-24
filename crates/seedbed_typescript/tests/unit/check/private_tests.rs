use crate::full::FileKind;
use crate::full::checked::{Error, PRIVATE_MISPLACED, PRIVATE_OUTSIDE, PRIVATE_RESERVED, read};

fn reject(source: &str, priority: usize, token: &str) {
    let start = source.find(token).unwrap();
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(source.as_bytes(), kind, 256, 64) else {
            panic!("expected checked refusal for {source}");
        };
        assert_eq!(hit.priority, priority, "{source}");
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + token.len()),
            "{source}"
        );
    }
}

#[test]
fn escaped_constructor_names_are_reserved() {
    reject("class C{#constructor;}", PRIVATE_RESERVED, "#constructor");
    reject(
        "/*🍐*/class C{#c\\u006fnstructor(){}}",
        PRIVATE_RESERVED,
        "#c\\u006fnstructor",
    );
}

#[test]
fn private_names_need_a_class_and_a_member_or_in_operand() {
    reject("#x in o;", PRIVATE_OUTSIDE, "#x");
    reject("o.#x;", PRIVATE_OUTSIDE, "#x");
    reject("class C{f(){return #x;}}", PRIVATE_MISPLACED, "#x");
    reject("class C{f(){return #x+o;}}", PRIVATE_MISPLACED, "#x");
    for text in [
        "class C{#x;f(o){return #x in o;}}",
        "class C{#x;f(o){return o.#x;}}",
        "class C{#x;f(o){return ()=>o.#x;}}",
        "class C{#construct;}",
    ] {
        assert!(
            read(text.as_bytes(), FileKind::Tsx, 256, 64).is_ok(),
            "{text}"
        );
    }
}
