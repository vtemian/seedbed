use crate::full::FileKind;
use crate::full::checked::{
    BINDING_DESTRUCTURING, BINDING_LET, BINDING_MISSING, BINDING_RESOURCE, DEFINITE_CONTEXT,
    DEFINITE_INITIALIZER, DEFINITE_TYPE, Error, read,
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
fn bindings_need_initializers() {
    reject("const x;", BINDING_MISSING, "x");
    reject("var {x};", BINDING_DESTRUCTURING, "{x}");
    reject("using {x}=y;", BINDING_RESOURCE, "{x}");
    accept("declare const x:T;");
    accept("for(const x of y);");
    accept("var x;");
}

#[test]
fn definite_assertions_need_types() {
    reject("let x! =1;", DEFINITE_INITIALIZER, "!");
    reject("let x!;", DEFINITE_TYPE, "!");
    reject("declare let x!:T;", DEFINITE_CONTEXT, "!");
    accept("let x!:T;");
}

#[test]
fn lexical_bindings_exclude_let() {
    reject("const l\\u0065t=1;", BINDING_LET, "l\\u0065t");
    reject("const [{x:[let]}]=y;", BINDING_LET, "let");
    accept("const [x=let]=y;");
    accept("var let=1;");
}
