use crate::full::FileKind;
use crate::full::checked::{Error, read};

#[test]
fn syntax_marks_only_the_selected_range() {
    for (text, part, rank) in [
        ("let x:*;", "*", 324),
        (
            "let x:function(string): number;",
            "function(string): number",
            324,
        ),
        ("let x:?number;", "?number", 325),
        ("let x:!number;", "!number", 325),
        ("let x:number?;", "number?", 326),
        ("let x:A.<B>;", ".", 327),
        ("let x:A.B /*π*/ .<C>;", ".", 327),
    ] {
        let start = text.rfind(part).unwrap();
        for kind in [FileKind::Ts, FileKind::Tsx] {
            let Err(Error::Violation(hit)) = read(text.as_bytes(), kind, 256, 64) else {
                panic!("expected rejection of {text}");
            };
            assert_eq!(hit.priority, rank, "{text}");
            assert_eq!(
                (hit.span.start, hit.span.stop),
                (start, start + part.len()),
                "{text}"
            );
        }
    }
}

#[test]
fn ordinary_types_and_optional_tuple_elements() {
    for text in [
        "let x:any;",
        "let x:number;",
        "let x:[number?];",
        "let x:A.B<C>;",
        "let x:A.B;",
        "let x:(s:string)=>number;",
    ] {
        for kind in [FileKind::Ts, FileKind::Tsx] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok(), "{text}");
        }
    }
}
