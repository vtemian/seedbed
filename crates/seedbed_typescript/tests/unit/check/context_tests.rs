use crate::full::FileKind;
use crate::full::checked::{
    Error, META_DEFER, META_NEW_TARGET, META_WRONG, SUPER_BASE, SUPER_CALL, SUPER_COMPUTED,
    SUPER_MEMBER, read,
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
            (start, start + token.len())
        );
    }
}

#[test]
fn meta_properties_distinguish_call_sites_and_enclosing_functions() {
    reject("/*🍐*/import.other('m');", META_WRONG, "other");
    reject("function f(){ return new.meta; }", META_WRONG, "meta");
    reject("const f=()=>new.target;", META_NEW_TARGET, "new.target");
    let source = "/*🍐*/import.defer /*gap*/;";
    let Err(Error::Violation(hit)) = read(source.as_bytes(), FileKind::Ts, 256, 64) else {
        panic!("expected a missing call");
    };
    let end = "/*🍐*/import.defer".len();
    assert_eq!(hit.priority, META_DEFER);
    assert_eq!((hit.span.start, hit.span.stop), (end, end));
    for text in [
        "import.meta;",
        "import.defer('m');",
        "function f(){ return ()=>new.target; }",
    ] {
        assert!(
            read(text.as_bytes(), FileKind::Tsx, 256, 64).is_ok(),
            "{text}"
        );
    }
}

#[test]
fn only_super_member_access_crosses_arrow_functions() {
    reject("class C{[super.x](){}}", SUPER_COMPUTED, "super");
    reject(
        "class C extends B{constructor(){(()=>super())();}}",
        SUPER_CALL,
        "super",
    );
    reject("function f(){return super.x;}", SUPER_MEMBER, "super");
    reject("class C{m(){return super.x;}}", SUPER_BASE, "super");
    for text in [
        "class C extends B{constructor(){super();}}",
        "class C extends B{f(){return ()=>super.x;}}",
        "({f(){return super.x;}});",
    ] {
        assert!(
            read(text.as_bytes(), FileKind::Ts, 256, 64).is_ok(),
            "{text}"
        );
    }
}
