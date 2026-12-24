use crate::full::FileKind;
use crate::full::checked::{Error, read};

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

fn accept(source: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        assert!(read(source.as_bytes(), kind, 256, 64).is_ok(), "{source}");
    }
}

#[test]
fn properties_belong_to_constructor_implementations() {
    reject("function f(public x:T){}", 82, "public x:T");
    reject("function f(public x:T){}", 82, "public x:T");
    reject(
        "class C{constructor(readonly {x}:T){}}",
        84,
        "readonly {x}:T",
    );
    reject(
        "class C{constructor(public ...x:T[]){}}",
        85,
        "public ...x:T[]",
    );
    reject("class C{m(override x:T){}}", 82, "override x:T");
    accept("class C{constructor(public readonly x:T){}}");
    accept("function f(x:T){}");
}
