extern crate std;

use std::sync::Mutex;

use crate::full::check_stack::{Cursor, Edge, Handle, Issue, Progress, Stack, View, walk};
use crate::full::checked::{Error, Suite, merge_local, read};
use crate::full::{FileKind, parse_source_file};
use alloc::vec::Vec;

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
        if let Some(first) = hits.indices.first {
            self.seen.lock().unwrap().push(first);
        }
        if let Some(second) = hits.indices.second {
            self.seen.lock().unwrap().push(second);
        }
        Progress {
            best: merge_local(&hits, progress.best),
            memo,
        }
    }
}

fn candidates(text: &str, expected: &[(usize, &str)], winner: usize) {
    let source = text.as_bytes();
    let Ok(file) = parse_source_file(source, FileKind::Ts, 256) else {
        panic!("raw parse failed for {text}");
    };
    let observed = Observed {
        suite: Suite::new(source, &file),
        seen: Mutex::new(Vec::new()),
    };
    let Ok(Some(best)) = walk(&observed, 64) else {
        panic!("expected index issue for {text}");
    };
    let seen = observed.seen.into_inner().unwrap();
    assert_eq!(seen.len(), expected.len());
    for (issue, (priority, spelling)) in seen.iter().zip(expected) {
        assert_eq!(issue.priority, *priority);
        assert_eq!(&text[issue.span.start..issue.span.stop], *spelling);
    }
    assert_eq!(best.priority, winner);
    let Err(Error::Violation(hit)) = read(source, FileKind::Ts, 256, 64) else {
        panic!("published entry missed index issue for {text}");
    };
    assert_eq!(hit.priority, winner);
    assert_eq!(hit.span.start, best.span.start);
    assert_eq!(hit.span.stop, best.span.stop);
}

#[test]
fn same_visit_reports_all_candidates_before_minimization() {
    candidates("type X={[k,]:T}", &[(202, ","), (207, "k")], 207);
    candidates("type X={[k?:string,]:T}", &[(202, ","), (205, "?")], 205);
    candidates(
        "type X={[...k:string,]:T}",
        &[(202, ","), (203, "...")],
        203,
    );
    candidates(
        "type X={[k:string,]}",
        &[(202, ","), (208, "[k:string,]")],
        208,
    );
    candidates("type X={static [k,]:T}", &[(200, "static")], 200);
}

fn rejection(text: &str, priority: usize, target: &str) {
    let Err(Error::Violation(hit)) = read(text.as_bytes(), FileKind::Ts, 256, 64) else {
        panic!("expected index issue for {text}");
    };
    assert_eq!(hit.priority, priority);
    assert_eq!(&text[hit.span.start..hit.span.stop], target);
}

#[test]
fn first_bad_modifier_and_immediate_parent_control_index_ownership() {
    rejection("class C{public [k:string]:T}", 200, "public");
    rejection("interface I{static [k:string]:T}", 200, "static");
    rejection("class C{f:{static [k:string]:T}}", 200, "static");
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for text in [
            "class C{static [k:string]:T}",
            "const C=class {static [k:string]:T};",
            "type X={readonly [k:number]:T}",
            "type X={[k]:T}",
        ] {
            assert!(read(text.as_bytes(), kind, 256, 64).is_ok());
        }
    }
}

#[test]
fn first_parameter_and_result_diagnostics_preserve_utf8_bytes() {
    rejection("type X={[]:T;}", 201, "[]:T;");
    rejection("type X={[a:string,b:number]:T}", 201, "a");
    rejection("type X={[...k:string]:T}", 203, "...");
    rejection("type X={[public π:string]:T}", 204, "π");
    rejection("type X={[k:string=x]:T}", 206, "k");
    rejection("type X={[k:string]}", 208, "[k:string]");
    rejection("type X={[k:string, /*📚*/ ]:T}", 202, ",");
}
