use crate::full::FileKind;
use crate::full::checked::{
    Error, RESOURCE_AMBIENT, RESOURCE_CASE, RESOURCE_IN, VARIABLE_TRAILING, read,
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
fn lists_restrict_resources_and_commas() {
    reject("var x,;", VARIABLE_TRAILING, ",");
    reject("for(using x in y);", RESOURCE_IN, "using x");
    reject(
        "declare namespace N{using x:T;}",
        RESOURCE_AMBIENT,
        "using x:T",
    );
    reject("switch(x){case 0:using y=z;}", RESOURCE_CASE, "using y=z");
    accept("switch(x){case 0:{using y=z;}}");
    accept("for(using x of y);");
    accept("var x,y;");
}
