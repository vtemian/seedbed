use crate::full::FileKind;
use crate::full::check_stack::Issue;
use crate::full::checked::{
    DUPLICATE_DEFAULT, Error, RETURN_OUTSIDE, SETTER_VALUE, STATIC_RETURN, THROW_LINE_BREAK, read,
};

fn fault(src: &str, rank: usize, fragment: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, 256, 64) else {
            panic!("expected checked refusal for {src}");
        };
        let start = src.find(fragment).unwrap();
        assert_eq!(hit.priority, rank);
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + fragment.len())
        );
    }
}

#[test]
fn second_default_ends_at_the_colon_and_does_not_count_nested_clauses() {
    fault(
        "switch(x){default:switch(y){default:}case 0: default /*🍐*/ : default:}",
        DUPLICATE_DEFAULT,
        "default /*🍐*/ :",
    );
    fault(
        "switch(x){default: return; default:}",
        RETURN_OUTSIDE,
        "return",
    );
    let src = b"switch(x){default:switch(y){default:}case 0:}";
    assert!(read(src, FileKind::Ts, 256, 64).is_ok());
}

#[test]
fn line_break_reports_the_zero_width_synthetic_identifier() {
    for line in ["\n", "\r\n", "/*\n*/", "\u{2028}", "\u{2029}"] {
        let src = alloc::format!("/*🍐*/throw{line}x;");
        let Err(Error::Violation(hit)) = read(src.as_bytes(), FileKind::Ts, 256, 64) else {
            panic!("missed line break {line:?}");
        };
        let pos = src.find("throw").unwrap() + 5;
        assert_eq!(hit.priority, THROW_LINE_BREAK);
        assert_eq!((hit.span.start, hit.span.stop), (pos, pos));
    }
    assert!(read(b"throw /**/ x;", FileKind::Tsx, 256, 64).is_ok());
    assert!(matches!(
        read(b"throw\nx; return;", FileKind::Dts, 256, 64),
        Err(Error::Violation(Issue { priority: 226, .. }))
    ));
}

#[test]
fn nearest_callable_or_static_block_controls_return() {
    fault("/*🍐*/if(x){return v;}", RETURN_OUTSIDE, "return");
    fault("class C{static{{return;}}}", STATIC_RETURN, "return");
    fault("class C{set x(v){if(v)return v;}}", SETTER_VALUE, "return");
    for src in [
        "class C{set x(v){return;}}",
        "class C{static{function f(){return 1;}}}",
        "class C{set x(v){const f=()=>{return v;};}}",
        "function f(){return 1;}",
    ] {
        assert!(read(src.as_bytes(), FileKind::Ts, 256, 64).is_ok());
    }
}
