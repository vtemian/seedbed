use crate::full::FileKind;
use crate::full::checked::{
    Error, OPERATOR_COALESCING, OPERATOR_DELETE_OPERAND, OPERATOR_DELETE_PRIVATE,
    OPERATOR_OPTIONAL_TAG, read,
};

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
fn coalescing_observes_the_parent_and_the_shape_of_the_left_branch() {
    for (text, token) in [
        ("a||b??c;", "a||b"),
        ("a&&b??c;", "a&&b"),
        ("a??b||c;", "a??b"),
        ("a??b&&c;", "b&&c"),
        ("/*🍐*/ a ?? b && c;", "b && c"),
    ] {
        rejects(text, OPERATOR_COALESCING, token);
    }
    for text in [
        "(a??b)||c;",
        "(a||b)??c;",
        "a??(b&&c);",
        "x=a||b??c;",
        "a+b??c&&d;",
    ] {
        accepts(text);
    }
}

#[test]
fn optional_template_marks_the_whole_literal() {
    rejects("obj?.tag`text`;", OPERATOR_OPTIONAL_TAG, "`text`");
    rejects("tag?.`a${x}`;", OPERATOR_OPTIONAL_TAG, "`a${x}`");
    rejects("obj?.tag!.x`🍐`;", OPERATOR_OPTIONAL_TAG, "`🍐`");
    accepts("obj?.tag!`🍐`;");
    accepts("(obj?.tag)`text`;");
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
        ("delete (x=>\r\n{return x;});", "x=>"),
        ("delete (x=>{\r\nreturn x;});", "x=>{"),
        ("delete (x=>{\u{2028}return x;});", "x=>{"),
        ("delete (x=>{\u{2029}return x;});", "x=>{"),
    ] {
        rejects(text, OPERATOR_DELETE_OPERAND, token);
    }
}

#[test]
fn overlapping_candidates_preserve_order_and_suppression_independence() {
    rejects("delete (a||b??c);", OPERATOR_COALESCING, "a||b");
    rejects("delete (a?.b`x`);", OPERATOR_DELETE_OPERAND, "a?.b`x`");
    rejects(
        "// @ts-ignore\ndelete (f());",
        OPERATOR_DELETE_OPERAND,
        "f()",
    );
    rejects(
        "delete (/a{3,2}/gg);",
        OPERATOR_DELETE_OPERAND,
        "/a{3,2}/gg",
    );
}
