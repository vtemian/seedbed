use crate::full::FileKind;
use crate::full::checked::{
    Error, REST_COMMA, REST_INITIALIZER, REST_LAST, REST_RENAMED, SPREAD_INITIALIZER,
    SPREAD_LAST_ARRAY, SPREAD_LAST_OBJECT, SPREAD_NESTED, SPREAD_OPTIONAL, SPREAD_TARGET, read,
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
fn rest_bindings_end_a_pattern() {
    reject("var [...x,y]=z;", REST_LAST, "x");
    reject("var [...x,]=z;", REST_COMMA, ",");
    reject("var {...x:y}=z;", REST_RENAMED, "y");
    reject("var [...x=y]=z;", REST_INITIALIZER, "=");
    accept("var [x,...y]=z;");
    accept("var {x,...y}=z;");
}

#[test]
fn assigned_spreads_end_a_literal() {
    reject("[...x,y]=z;", SPREAD_LAST_ARRAY, "...x");
    reject("({...x,y}=z);", SPREAD_LAST_OBJECT, "...x");
    reject("[...x,]=z;", REST_COMMA, ",");
    reject("[...x=y]=z;", SPREAD_INITIALIZER, "=");
    reject("({...{x}}=z);", SPREAD_NESTED, "{x}");
    reject("({...f()}=z);", SPREAD_TARGET, "f()");
    reject("({...x?.y}=z);", SPREAD_OPTIONAL, "x?.y");
    reject("({x:[{...f()}]}=z);", SPREAD_TARGET, "f()");
    accept("[...x,y];");
    accept("({...x,y});");
    accept("({...(x.y)}=z);");
}

#[test]
fn nested_spreads_only_end_a_pattern_when_the_owner_is_a_target() {
    accept("const a = {x: [...y,]};");
    accept("const b = [{...x,}];");
    reject("var {x: [...y,]} = z;", REST_COMMA, ",");
    reject("({x: [...y,]} = z);", REST_COMMA, ",");
    reject("[{...x, y}] = z;", SPREAD_LAST_OBJECT, "...x");
}
