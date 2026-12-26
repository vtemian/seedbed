extern crate std;

use alloc::vec::Vec;
use std::sync::Mutex;

use super::marks as method;
use crate::check::generator_check::marks as generator;
use crate::full::check_stack::{Cursor, Edge, Handle, Issue, Progress, Stack, View, walk};
use crate::full::checked::{Error, Suite, merge_local, read};
use crate::full::{FileKind, parse_source_file};
use crate::text::Span;

fn rejection(text: &str, part: &str, emit: fn(Span) -> Issue) {
    let start = text.find(part).unwrap();
    let stop = start + part.len();
    let expected = emit(Span { start, stop });
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(text.as_bytes(), kind, 256, 64) else {
            panic!("expected rejection of {text}");
        };
        assert_eq!(hit.priority, expected.priority, "{text}");
        assert_eq!((hit.span.start, hit.span.stop), (start, stop), "{text}");
    }
}

#[test]
fn object_methods_check_the_first_modifier_and_the_last_scalar() {
    rejection("({public f(){}});", "public", method::emit_object_modifiers);
    rejection("({f?(){}});", "?", method::emit_optional);
    rejection("({f!(){}});", "!", method::emit_definite);
    rejection("({f();});", ";", method::emit_missing_body);
    rejection("({f():𝒙});", "𝒙", method::emit_missing_body);
    rejection("({*f();})", ";", method::emit_missing_body);
    rejection("({*f?(){}})", "?", method::emit_optional);
}

#[test]
fn class_and_object_owners_differ() {
    rejection(
        "abstract class C{abstract f(){}}",
        "f",
        method::emit_abstract_body,
    );
    rejection(
        "class C{*constructor(){}}",
        "constructor",
        method::emit_generator_name,
    );
    rejection(
        r"class C{*con\u0073tructor(){}}",
        r"con\u0073tructor",
        method::emit_generator_name,
    );
    rejection("declare function* f();", "*", generator::emit_ambient);
    rejection("declare class C{*g();}", "*", generator::emit_ambient);
    rejection(
        "function* f(); function* f(){}",
        "*",
        generator::emit_missing_body,
    );
    rejection("class C{*f(); *f(){}}", "*", generator::emit_missing_body);
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for accepted in [
            "({async *f(){}});",
            "({*constructor(){}});",
            "abstract class C{abstract f?();}",
            "class C{*g(){}}",
            "const h = function*() {}",
            "class C<T>{constructor(){}}",
        ] {
            assert!(
                read(accepted.as_bytes(), kind, 256, 64).is_ok(),
                "{accepted}"
            );
        }
    }
}

struct Recording<'a> {
    suite: Suite<'a>,
    groups: Mutex<Vec<(Option<Issue>, Option<Issue>)>>,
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
        if hits.method.is_some() || hits.generator.is_some() {
            self.groups
                .lock()
                .unwrap()
                .push((hits.method, hits.generator));
        }
        Progress {
            best: merge_local(&hits, progress.best),
            memo,
        }
    }
}

#[test]
fn generator_suppression_is_confined_to_the_same_object_method() {
    let src = "class C{*constructor();} ({*f();}); function* g();";
    let Ok(file) = parse_source_file(src.as_bytes(), FileKind::Ts, 256) else {
        panic!("raw parse failed");
    };
    let log = Recording {
        suite: Suite::new(src.as_bytes(), &file),
        groups: Mutex::new(Vec::new()),
    };
    let Ok(Some(best)) = walk(&log, 64) else {
        panic!("missing diagnostics");
    };
    let groups = log.groups.into_inner().unwrap();
    let [(Some(m), Some(g)), (Some(object), None), (None, Some(last))] = groups.as_slice() else {
        panic!("unexpected local method and generator candidates");
    };
    assert_eq!(m.priority, method::emit_generator_name(m.span).priority);
    assert_eq!(g.priority, generator::emit_missing_body(g.span).priority);
    assert_eq!(
        object.priority,
        method::emit_missing_body(object.span).priority
    );
    assert_eq!(last.priority, g.priority);
    assert!(m.priority < g.priority && g.span.start < m.span.start);
    assert_eq!((best.priority, best.span.start), (g.priority, g.span.start));
}
