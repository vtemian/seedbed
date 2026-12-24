use crate::full::FileKind;
use crate::full::checked::{Error, OPERATOR_DELETE_OPERAND, OPERATOR_DELETE_PRIVATE, read};

fn rejects(text: &str, priority: usize, token: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(text.as_bytes(), kind, 256, 96) else {
            panic!("expected an operator violation for {text}");
        };
        let start = text.find(token).unwrap();
        assert_eq!(hit.priority, priority, "{text}");
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + token.len()),
            "{text}"
        );
    }
}

fn accepts(text: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        assert!(read(text.as_bytes(), kind, 256, 96).is_ok(), "{text}");
    }
}

#[test]
fn deletion_skips_parentheses_only() {
    rejects("delete (((obj.x!)));", OPERATOR_DELETE_OPERAND, "obj.x!");
    rejects("delete (((x)));", OPERATOR_DELETE_OPERAND, "x");
    rejects(
        "class C{#x; f(){delete ((this.#x));}}",
        OPERATOR_DELETE_PRIVATE,
        "this.#x",
    );
    for text in [
        "delete a[b];",
        "delete (o?.x);",
        "delete ((a.x));",
        "f((a));",
    ] {
        accepts(text);
    }
}

#[test]
fn deletion_uses_the_compiler_operand_location() {
    for (text, token) in [
        ("delete (function named(){});", "named"),
        ("delete (function(){});", "function"),
        ("delete (class C{});", "C"),
        ("delete (class {});", "class"),
        ("function* f(){delete (yield x);}", "yield"),
        ("delete (x /*gap*/ satisfies T);", "satisfies"),
        ("delete (x=>x);", "x=>x"),
        ("delete (x=>{return x;});", "x=>{return x;}"),
        ("delete (x=>{\r\nreturn x;});", "x=>{"),
        ("delete (x=>{\u{2028}return x;});", "x=>{"),
        ("delete (x=>{\u{2029}return x;});", "x=>{"),
    ] {
        rejects(text, OPERATOR_DELETE_OPERAND, token);
    }
}
