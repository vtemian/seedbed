use crate::full::FileKind;
use crate::full::checked::{Error, read};

#[test]
fn the_first_present_field_wins_within_a_constructor() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for (src, marked) in [
            ("class C { constructor< /*🍐*/ T, U >() {} }", "T, U"),
            (
                "class C { constructor(): Result<number> {} }",
                "Result<number>",
            ),
            ("class C { constructor<T>(): U {} }", "T"),
            (
                "class C { constructor(): U {} } class D { constructor<T>() {} }",
                "U",
            ),
        ] {
            let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, 256, 64) else {
                panic!("expected a constructor issue for {src}");
            };
            assert_eq!(&src[hit.span.start..hit.span.stop], marked);
        }
        assert!(read(b"class C<T> { constructor() {} }", kind, 256, 64).is_ok());
        assert!(read(b"class C { m<T>(): T { return x; } }", kind, 256, 64).is_ok());
    }
}
