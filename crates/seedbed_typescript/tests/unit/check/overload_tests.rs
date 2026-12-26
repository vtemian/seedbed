use alloc::borrow::ToOwned;
use alloc::string::String;

use super::{Sibling, covers, recall};
use crate::full::FileKind;
use crate::full::checked::{Error, read};
use crate::parser::full::check_stack::{Cursor, Edge, Handle, Issue, Progress, Stack, View, walk};
use crate::parser::full::check_view::{Tag, child, header, next};
use crate::parser::full::roles::locate;
use crate::parser::full::{SourceFile, parse_source_file};
use crate::text::Span;

fn issue(src: &str) -> Option<(usize, String)> {
    match read(src.as_bytes(), FileKind::Ts, 1024, usize::MAX) {
        Ok(_) => None,
        Err(Error::Violation(hit)) => {
            Some((hit.priority, src[hit.span.start..hit.span.stop].to_owned()))
        }
        Err(Error::File(_) | Error::Capacity) => panic!("expected a tree for {src}"),
    }
}

#[test]
fn members_after_a_nested_class_still_see_their_siblings() {
    let nested = "class A { m() { class B { m() {} n() {} } } n() { class C { m() {} } } }";
    assert_eq!(issue(nested), None);
    let repeated = "class A { m() { class B { m() {} } } n() {} n() {} }";
    assert_eq!(issue(repeated).map(|hit| hit.1), Some("n".to_owned()));
    let inner = "class A { m() { class B { k() {} k() {} } } }";
    assert_eq!(issue(inner).map(|hit| hit.1), Some("k".to_owned()));
}

#[test]
fn sibling_lists_at_one_depth_stay_apart() {
    let blocks = "function f() { function g() {} } function h() { function g() {} }";
    assert_eq!(issue(blocks), None);
    let types = "interface I { m(): void } class C { m() {} } namespace N { function m() {} }";
    assert_eq!(issue(types), None);
    let last = "class C { m() {} } class D { m() {} m() {} }";
    assert_eq!(issue(last).map(|hit| hit.1), Some("m".to_owned()));
}

#[test]
fn a_known_implementation_is_found_past_other_members() {
    assert_eq!(issue("class C { a(); a() {} b(); b() {} }"), None);
    let named = issue("class C { a(); b() {} a() {} }");
    assert_eq!(named.map(|hit| hit.1), Some("b".to_owned()));
}

struct Recalls<'a> {
    src: &'a [u8],
    file: &'a SourceFile,
}

fn members(file: &SourceFile, owner: Handle, slot: usize) -> usize {
    let mut count = 0;
    while child(file, owner, slot, count).is_some() {
        count += 1;
    }
    count
}

fn counted(best: Option<Issue>, step: usize) -> Issue {
    let before = best.map_or(0, |issue| issue.priority);
    Issue {
        priority: before + step,
        span: Span { start: 0, stop: 0 },
    }
}

impl View for Recalls<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        next(self.file, parent, cursor)
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let Progress { best, memo } = progress;
        let Some(info) = header(self.file, node) else {
            return Progress { best, memo };
        };
        if !matches!(info.tag, Tag::MethodDeclaration) {
            return Progress { best, memo };
        }
        let owner = path.ancestor(0).expect("a method has an owner").parent;
        let slot = locate(self.file, owner, 8).expect("a class has members");
        let level = path.depth() - 1;
        let known = memo
            .get(level)
            .filter(|entry| covers(entry, owner, slot))
            .map(|entry| entry.list.len());
        let mut memo = recall(self.src, self.file, &info, path, memo);
        let entry = &mut memo[level];
        assert!(covers(entry, owner, slot));
        if let Some(length) = known {
            assert_eq!(entry.list.len(), length);
            return Progress {
                best: Some(counted(best, 1)),
                memo,
            };
        }
        assert_eq!(entry.list.len(), members(self.file, owner, slot));
        let mine = info.span.start;
        assert!(entry.list.iter().any(|sibling| sibling.start == mine));
        assert!(entry.list.iter().all(|sibling| sibling.print != 0));
        entry.list.push(Sibling { start: 0, print: 0 });
        Progress {
            best: Some(counted(best, 100)),
            memo,
        }
    }
}

fn builds_and_reuses(src: &str) -> usize {
    let Ok(file) = parse_source_file(src.as_bytes(), FileKind::Ts, 1024) else {
        panic!("expected a tree for {src}");
    };
    let view = Recalls {
        src: src.as_bytes(),
        file: &file,
    };
    let Ok(Some(total)) = walk(&view, usize::MAX) else {
        panic!("expected methods in {src}");
    };
    total.priority
}

#[test]
fn recall_stores_one_list_per_level_and_siblings_reuse_it() {
    assert_eq!(builds_and_reuses("class C { m() {} n() {} o() {} }"), 102);
    let nested = "class A { m() { class B { x() {} y() {} } } n() {} }";
    assert_eq!(builds_and_reuses(nested), 202);
    let apart = "class C { m() {} n() {} } class D { m() {} n() {} }";
    assert_eq!(builds_and_reuses(apart), 202);
}

fn expects(cases: &[(&str, Option<(usize, &str)>)]) {
    for (src, wanted) in cases {
        let wanted = wanted.map(|(priority, text)| (priority, text.to_owned()));
        assert_eq!(issue(src), wanted, "{src}");
    }
}

#[test]
fn computed_names_match_only_when_they_are_readable() {
    expects(&[
        ("class C{f();[x](){}}", None),
        ("class C{[x]();[x](){}}", None),
        ("class C{[x](){}[x](){}}", None),
        ("class C{[x]();f(){}}", None),
        ("class C{[x.y]();[x.y](){}}", None),
        ("class C{f();[x](){}f(){}}", None),
        (r#"class C{["a"]();["a"](){}}"#, None),
        (r#"class C{["a"](){}a(){}}"#, Some((168, r#"["a"]"#))),
    ]);
}

#[test]
fn number_and_private_names_keep_their_own_spaces() {
    expects(&[
        (r#"class C{1();"1"(){}}"#, None),
        (r#"class C{1.0();"1"(){}}"#, None),
        (r#"class C{1(){}"1"(){}}"#, Some((168, "1"))),
        (r#"class C{1();"2"(){}}"#, Some((163, r#""2""#))),
        ("class C{#a(){}a(){}}", None),
        ("class C{#a();#a(){}}", None),
        ("class C{#a();a(){}}", Some((163, "a"))),
        ("class C{a();#a(){}}", Some((163, "#a"))),
    ]);
}

#[test]
fn constructor_overloads_match_each_other() {
    expects(&[
        ("class C{constructor();constructor(a){}}", None),
        ("class C{m(){}constructor();constructor(){}}", None),
        (r#"class C{constructor();"constructor"(){}}"#, None),
        ("declare class C{constructor();constructor(a);}", None),
        (
            "class C{constructor(){}constructor(){}}",
            Some((167, "constructor")),
        ),
        (
            "class C{constructor();m(){}constructor(){}}",
            Some((164, "constructor")),
        ),
        ("class C{constructor()}", Some((164, "constructor"))),
        (
            "class C{constructor();static constructor(){}}",
            Some((147, "static")),
        ),
    ]);
}
