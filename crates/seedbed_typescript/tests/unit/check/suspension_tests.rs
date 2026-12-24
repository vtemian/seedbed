use crate::full::FileKind;
use crate::full::checked::{
    AWAIT_CONTEXT, AWAIT_SCRIPT, AWAIT_STATIC, DEFAULT_AWAIT, DEFAULT_YIELD, Error, YIELD_CONTEXT,
    read,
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
fn await_requires_an_async_function_or_a_module() {
    reject("/*🍐*/await x;", AWAIT_SCRIPT, "await");
    reject("function f(){await x;}", AWAIT_CONTEXT, "await");
    reject("class C{static{await x;}}", AWAIT_STATIC, "await x");
    accept("await x;export {};");
    accept("async function f(){await x;}");
    accept("class C{static{async()=>await x;}}");
}

#[test]
fn defaults_exclude_suspension_in_the_same_function() {
    reject("async function f(x=await y){}", DEFAULT_AWAIT, "await y");
    reject("async function f({y=await x}){}", DEFAULT_AWAIT, "await x");
    reject("function* f([x=yield y]){}", DEFAULT_YIELD, "yield");
    accept("async function f(x=async()=>await y){}");
    accept("function* f(x=function*(){yield y;}){}");
}

#[test]
fn yield_requires_a_generator() {
    reject("yield x;", YIELD_CONTEXT, "yield");
    reject(
        "function* f(){function g(){yield x;}}",
        YIELD_CONTEXT,
        "yield",
    );
    accept("function* f(){yield x;}");
}
