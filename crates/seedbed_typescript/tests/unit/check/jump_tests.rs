use crate::full::FileKind;
use crate::full::check_stack::Issue;
use crate::full::checked::{
    BREAK_TARGET, CONTINUE_TARGET, CROSS_FUNCTION, DUPLICATE_LABEL, Error, UNBOUND_BREAK,
    UNBOUND_CONTINUE, read,
};

fn fault(src: &str, rank: usize, fragment: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, 256, 64) else {
            panic!("expected checked refusal for {src}");
        };
        let start = src.rfind(fragment).unwrap();
        assert_eq!(hit.priority, rank);
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + fragment.len())
        );
    }
}

#[test]
fn jumps_only_see_current_ancestors() {
    fault("while(x){break;}/*🍐*/break;", UNBOUND_BREAK, "break;");
    fault(
        "switch(x){default:continue;}",
        UNBOUND_CONTINUE,
        "continue;",
    );
    fault("while(x){(()=>{break;})();}", CROSS_FUNCTION, "break;");
    fault(
        "outer:while(x){function f(){continue outer;}}",
        CROSS_FUNCTION,
        "continue outer;",
    );
    fault("class C{static{break;}}", CROSS_FUNCTION, "break;");
    fault("done:{} break done;", BREAK_TARGET, "break done;");
    fault(
        "a:b:{while(x){continue a;}}",
        CONTINUE_TARGET,
        "continue a;",
    );
    for src in [
        "switch(x){default:break;}",
        "while(x){switch(y){default:continue;}}",
        "a:b:while(x){continue a;}",
        "a:b:for(;;){continue b;}",
        "label:{break label;}",
    ] {
        assert!(read(src.as_bytes(), FileKind::Ts, 256, 64).is_ok());
    }
}

#[test]
fn label_lookup_replays_unicode_scalar_values() {
    fault(r"a:{\u0061:{}}", DUPLICATE_LABEL, r"\u0061");
    fault(r"𐐀:{\u{10400}:{}}", DUPLICATE_LABEL, r"\u{10400}");
    for src in [
        r"a:{} \u0061:{}",
        r"a:{function f(){\u0061:{}}}",
        r"\u0061:while(x){continue a;}",
        r"𐐀:{break \u{10400};}",
    ] {
        assert!(read(src.as_bytes(), FileKind::Tsx, 256, 64).is_ok());
    }
    assert!(matches!(
        read(b"break; continue;", FileKind::Dts, 256, 64),
        Err(Error::Violation(Issue { priority: 226, .. }))
    ));
}
