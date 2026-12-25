extern crate std;

use crate::check::accessor_check::marks as accessor;
use crate::check::parameter_check::marks as param;
use crate::check::receiver_check::marks as receiver;
use crate::full::check_stack::{Cursor, Edge, Handle, Issue, Progress, Stack, View, walk};
use crate::full::checked::{Error, Suite, merge_local, read};
use crate::full::{FileKind, parse_source_file};
use alloc::vec::Vec;
use std::sync::Mutex;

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

#[test]
fn receiver_placement_precedes_restricted_owner() {
    rejection("function f(x,this:T){}", "this:T", receiver::emit_placement);
    rejection(
        "class C{constructor(v,this:T){}}",
        "this:T",
        receiver::emit_placement,
    );
    rejection(
        "class C{constructor(this:T){}}",
        "this:T",
        receiver::emit_constructor,
    );
    rejection(
        "interface F{new(this:T):F}",
        "this:T",
        receiver::emit_constructor,
    );
    rejection(
        "type F=new(this:T)=>T",
        "this:T",
        receiver::emit_constructor,
    );
    rejection("const f=(this:T)=>0", "this:T", receiver::emit_arrow);
    rejection(
        "class C{get x(this:C){}}",
        "this:C",
        receiver::emit_accessor,
    );
    rejection(
        "class C{set x(this:C,v:T){}}",
        "this:C",
        receiver::emit_accessor,
    );
    accept("function f(this:T,y){}");
    accept("type F=(this:T)=>T");
}

#[test]
fn accessors_have_local_priority_and_precise_anchors() {
    rejection("class C{get x<T>(){}}", "x", accessor::emit_type_parameters);
    rejection("class C{get x(v){}}", "x", accessor::emit_getter_arity);
    rejection("class C{set x(){}}", "x", accessor::emit_setter_arity);
    rejection("class C{set x(v):T{}}", "x", accessor::emit_setter_return);
    rejection("class C{set x(...v){}}", "...", accessor::emit_setter_rest);
    rejection("class C{set x(v?){}}", "?", accessor::emit_setter_optional);
    rejection("class C{set x(v=1){}}", "x", accessor::emit_setter_default);
    rejection("class C{get x():T;}", ";", accessor::emit_missing_body);
    rejection("class C{get x():𝒙}", "𝒙", accessor::emit_missing_body);
    rejection(
        "abstract class C{abstract get x(){}}",
        "x",
        accessor::emit_abstract_body,
    );
    rejection(
        "class C{get constructor(){}}",
        "constructor",
        accessor::emit_constructor_name,
    );
    rejection(
        r"class C{get con\u0073tructor(){}}",
        r"con\u0073tructor",
        accessor::emit_constructor_name,
    );
    accept("({get constructor(){return 1}})");
    accept("interface I{get x():T;set x(v:T);}");
    accept("abstract class C{abstract get x():T;}");
}

struct Recording<'a> {
    suite: Suite<'a>,
    seen: Mutex<Vec<(Issue, Issue)>>,
}

impl View for Recording<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        self.suite.next(parent, cursor)
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let (hits, memo) = self.suite.survey(node, path, progress.memo);
        let Some(hits) = hits else {
            return Progress {
                best: progress.best,
                memo,
            };
        };
        if let (Some(p), Some(a)) = (hits.parameters, hits.accessor) {
            self.seen.lock().unwrap().push((p, a));
        }
        Progress {
            best: merge_local(&hits, progress.best),
            memo,
        }
    }
}

#[test]
fn signature_and_setter_keep_both_candidates_in_check_order() {
    let source = "class C{set x(...v?:T[]) {}}";
    let bytes = source.as_bytes();
    let Ok(file) = parse_source_file(bytes, FileKind::Ts, 256) else {
        panic!("raw parse failed");
    };
    let log = Recording {
        suite: Suite::new(bytes, &file),
        seen: Mutex::new(Vec::new()),
    };
    let Ok(Some(best)) = walk(&log, 64) else {
        panic!("missing double report");
    };
    let reports = log.seen.into_inner().unwrap();
    let [(p, a)] = reports.as_slice() else {
        panic!("wrong number of overlapping reports");
    };
    assert_eq!(p.priority, param::emit_rest_optional(p.span).priority);
    assert_eq!(a.priority, accessor::emit_setter_rest(a.span).priority);
    assert_eq!(&source[p.span.start..p.span.stop], "?");
    assert_eq!(&source[a.span.start..a.span.stop], "...");
    assert!(p.priority < a.priority);
    assert_eq!(best.priority, a.priority);
}
