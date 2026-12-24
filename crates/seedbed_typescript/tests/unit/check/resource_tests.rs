use crate::full::FileKind;
use crate::full::checked::{
    AWAIT_USING, Error, RESOURCE_MODIFIERS, STATIC_RESOURCE, VARIABLE_UNBLOCKED, read,
};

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
fn declarations_need_a_block() {
    reject("if(x)let a;", VARIABLE_UNBLOCKED, "let a;");
    reject("while(x)a:b:const c=1;", VARIABLE_UNBLOCKED, "const c=1;");
    reject("with(x)using a=b;", VARIABLE_UNBLOCKED, "using a=b;");
    accept("if(x){let a;}");
    accept("if(x)var a;");
    accept("a:let b;");
}

#[test]
fn resources_require_an_async_scope() {
    reject("export using x=y;", RESOURCE_MODIFIERS, "export");
    reject("await using x=y;", AWAIT_USING, "await");
    reject("function f(){await using x=y;}", AWAIT_USING, "await");
    reject(
        "class C{static{await using x=y;}}",
        STATIC_RESOURCE,
        "await using x=y",
    );
    accept("await using x=y;export {};");
    accept("async function f(){await using x=y;}");
}
