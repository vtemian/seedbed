use crate::full::FileKind;
use crate::full::checked::{Error, read};

fn rejection(text: &str, priority: usize, target: &str) {
    let Err(Error::Violation(hit)) = read(text.as_bytes(), FileKind::Ts, 256, 64) else {
        panic!("expected index issue for {text}");
    };
    assert_eq!(hit.priority, priority);
    assert_eq!(&text[hit.span.start..hit.span.stop], target);
}

#[test]
fn first_bad_modifier_and_immediate_parent_control_index_ownership() {
    rejection("class C{public [k:string]:T}", 200, "public");
    rejection("interface I{static [k:string]:T}", 200, "static");
    rejection("class C{f:{static [k:string]:T}}", 200, "static");
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for text in [
            "class C{static [k:string]:T}",
            "const C=class {static [k:string]:T};",
            "type X={readonly [k:number]:T}",
            "type X={[k]:T}",
        ] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok());
        }
    }
}

#[test]
fn first_parameter_and_result_diagnostics_preserve_utf8_bytes() {
    rejection("type X={[]:T;}", 201, "[]:T;");
    rejection("type X={[a:string,b:number]:T}", 201, "a");
    rejection("type X={[...k:string]:T}", 203, "...");
    rejection("type X={[public π:string]:T}", 204, "π");
    rejection("type X={[k:string=x]:T}", 206, "k");
    rejection("type X={[k:string]}", 208, "[k:string]");
    rejection("type X={[k:string, /*📚*/ ]:T}", 202, ",");
}
