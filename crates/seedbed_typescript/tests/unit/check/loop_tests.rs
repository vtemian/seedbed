extern crate std;

use alloc::vec::Vec;
use std::sync::Mutex;

use crate::full::check_stack::{Cursor, Edge, Handle, Issue, Progress, Stack, View, walk};
use crate::full::checked::{Error, Suite, merge_local, read};
use crate::full::{FileKind, parse_source_file};

fn reject(text: &str, priority: usize, fragment: &str) {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let Err(Error::Violation(hit)) = read(text.as_bytes(), kind, 256, 64) else {
            panic!("expected checked refusal for {text}");
        };
        assert_eq!(hit.priority, priority, "{text}");
        let start = text.find(fragment).unwrap();
        assert_eq!(
            (hit.span.start, hit.span.stop),
            (start, start + fragment.len())
        );
    }
}

#[test]
fn declarations_preserve_name_and_token_ranges() {
    reject("for(let key,/*🍐*/[y] of xs);", 19, "[");
    reject("for(let a,b,c in obj);", 19, "b");
    reject("for(const entry:T = val of xs);", 20, "entry");
    reject("for(let name:T of xs);", 21, "name");
    reject(r"for(\u0061sync of xs);", 22, r"\u0061sync");
    reject("for({key} in obj);", 25, "{key}");
    reject("for(let [κ] in obj);", 25, "[κ]");
    for text in ["for(;;);", "for(async in obj);", "for(let [k] of xs);"] {
        assert!(read(text.as_bytes(), FileKind::Ts, 256, 64).is_ok());
    }
}

#[test]
fn await_uses_the_final_module_and_nearest_function() {
    reject("for await(x of xs);", 23, "await");
    reject("export {}; function f(){for await(x of xs);}", 23, "await");
    reject("class C{static{for await(x of xs);}}", 24, "await");
    reject(
        "class C{static{function f(){for await(x of xs);}}}",
        23,
        "await",
    );
    for text in [
        "for await(x of xs); export {};",
        "for await(x of xs); import.meta;",
        "async function f(){for await(x of xs);}",
        "class C{static{async function f(){for await(x of xs);}}}",
    ] {
        assert!(read(text.as_bytes(), FileKind::Ts, 256, 64).is_ok());
    }
    assert!(matches!(
        read(b"for await(x of xs);", FileKind::Dts, 256, 64),
        Err(Error::Violation(Issue { priority: 226, .. }))
    ));
}

#[test]
fn wrapper_walk_preserves_the_outer_operand() {
    reject("for ((f() as any) in obj);", 30, "(f() as any)");
    reject("for (f() satisfies T of xs);", 30, "satisfies");
    reject("for ((obj?.x)! in obj);", 31, "(obj?.x)!");
    reject("for (obj?.x.y of xs);", 31, "obj?.x.y");
    for text in [
        "for ((obj?.x).y of xs);",
        "for(x! in obj);",
        "for([x] of xs);",
    ] {
        assert!(read(text.as_bytes(), FileKind::Ts, 256, 64).is_ok());
    }
    assert!(read(b"for ((<T>obj.x) of xs);", FileKind::Ts, 256, 64).is_ok());
    assert!(matches!(
        read(b"for (f() of xs);", FileKind::Dts, 256, 64),
        Err(Error::Violation(Issue { priority: 226, .. }))
    ));
}

struct Observed<'a> {
    suite: Suite<'a>,
    seen: Mutex<Vec<Issue>>,
}

impl View for Observed<'_> {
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
        let head = &hits.loop_head;
        for (priority, span) in [
            (19, head.declarations.multiple),
            (20, head.declarations.initialized),
            (21, head.declarations.annotated),
            (22, head.async_name),
            (23, head.waiting.context),
            (24, head.waiting.in_static),
            (25, head.destructured),
            (30, hits.loop_target.invalid),
            (31, hits.loop_target.optional),
        ] {
            if let Some(span) = span {
                self.seen.lock().unwrap().push(Issue { priority, span });
            }
        }
        Progress {
            best: merge_local(&hits, progress.best),
            memo,
        }
    }
}

fn overlap(text: &str, expected: &[(usize, &str)], winner: usize) {
    let source = text.as_bytes();
    let Ok(file) = parse_source_file(source, FileKind::Ts, 256) else {
        panic!("raw parse failed for {text}");
    };
    let observed = Observed {
        suite: Suite::new(source, &file),
        seen: Mutex::new(Vec::new()),
    };
    let Ok(Some(best)) = walk(&observed, 64) else {
        panic!("missing loop diagnostics");
    };
    assert_eq!(best.priority, winner);
    let seen = observed.seen.into_inner().unwrap();
    assert_eq!(seen.len(), expected.len());
    for (issue, (priority, spelling)) in seen.iter().zip(expected) {
        assert_eq!(issue.priority, *priority);
        assert_eq!(&text[issue.span.start..issue.span.stop], *spelling);
    }
    let Err(Error::Violation(hit)) = read(source, FileKind::Ts, 256, 64) else {
        panic!("published read missed the loop diagnostic");
    };
    assert_eq!(hit.priority, best.priority);
    assert_eq!(hit.span.start, best.span.start);
    assert_eq!(hit.span.stop, best.span.stop);
}

#[test]
fn all_head_issues_reach_the_fold_in_priority_order() {
    overlap("for(let [p], q in obj);", &[(19, "q"), (25, "[p]")], 25);
    overlap("for(let [p]:T in obj);", &[(21, "[p]"), (25, "[p]")], 21);
    overlap(
        "for await(obj?.key of xs);",
        &[(23, "await"), (31, "obj?.key")],
        23,
    );
}
