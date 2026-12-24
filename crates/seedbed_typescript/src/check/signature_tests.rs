use crate::check::parameter_check::marks as param;
use crate::full::FileKind;
use crate::full::check_stack::Issue;
use crate::full::checked::{Error, read};

use crate::text::Span;

fn rejection(src: &str, focus: &str, emit: fn(Span) -> Issue) {
    let start = src.find(focus).unwrap();
    let stop = start + focus.len();
    let want = emit(Span { start, stop });
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, 256, 64) else {
            panic!("expected rejection of {src}");
        };
        assert_eq!(hit.priority, want.priority, "{src}");
        assert_eq!((hit.span.start, hit.span.stop), (start, stop), "{src}");
    }
}

fn accept(src: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        assert!(read(src.as_bytes(), kind, 256, 64).is_ok(), "{src}");
    }
}

#[test]
fn parameter_sequence_keeps_optional_seen_across_defaults() {
    rejection("function f(...xs,y){}", "...", param::emit_rest_last);
    rejection("function f(...xs,){}", ",", param::emit_rest_comma);
    rejection("function f(...xs?){}", "?", param::emit_rest_optional);
    rejection("function f(...xs=[]){}", "xs", param::emit_rest_initializer);
    rejection("function f(v?=1){}", "v", param::emit_optional_initializer);
    rejection(
        "function f(x?,y=0,z){}",
        "z",
        param::emit_required_after_optional,
    );
    rejection("function f(...v?,x){}", "...", param::emit_rest_last);
    accept("function f(x=0,z){}");
    accept("declare function f(...x:T[],):void;");
    accept("function f(x?,y=0){}");
}

#[test]
fn binding_owner_consumes_only_adjacent_pattern_and_name_pairs() {
    rejection(
        "function f({x}?:T){}",
        "{x}?:T",
        param::emit_binding_optional,
    );
    rejection(
        "declare function f(v=1):void;",
        "v=1",
        param::emit_bodyless_default,
    );
    rejection(
        "declare function f([{x=1}]):void;",
        "x",
        param::emit_bodyless_default,
    );
    rejection(
        "declare function f({a:[{v=1}]}):void;",
        "v",
        param::emit_bodyless_default,
    );
    accept("declare function f({x}?:T):void;");
    accept("function f([{x=1}]){}");
    accept("function f(){const [{x=0}]=list}");
}
