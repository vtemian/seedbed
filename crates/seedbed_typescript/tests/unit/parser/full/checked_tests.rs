use super::check_view::{child, header};
use super::{
    ENUM_MEMBER_PRIVATE_NAME, Error, FileError, FileKind, Handle, Issue, evaluate, read, run,
};
use crate::full::pragma::PragmaIssue;
use crate::full::{StageError, parse_source_file};
use crate::{ParseError, Span, TokenKind};

#[test]
fn private_enum_keys_keep_their_source_range_and_global_priority() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for (src, key) in [
            ("enum E { #x, #y }", "#x"),
            ("/*🍐*/ enum E { #𝒙 = 1, Y }", "#𝒙"),
            ("let missing; enum E { #later }", "#later"),
            ("// @ts-ignore\nenum E { #suppressed }", "#suppressed"),
            ("await(x); f<T>+x; export enum E { #after }", "#after"),
        ] {
            let Err(Error::Violation(hit)) = read(src.as_bytes(), kind, 256, 64) else {
                panic!("expected enum rejection for {src}");
            };
            assert_eq!(hit.priority, ENUM_MEMBER_PRIVATE_NAME);
            let start = src.find(key).unwrap();
            assert_eq!((hit.span.start, hit.span.stop), (start, start + key.len()));
        }
    }
}

#[test]
fn clean_sources_preserve_eof_and_selection() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for src in [
            "enum E { x, y }",
            "enum E { \"#x\" = 1 }",
            "class C { #x; }",
            "let missing;",
            "await(x); export enum E { x }",
            "class C { f(); [x]() {} }",
        ] {
            let Ok(file) = read(src.as_bytes(), kind, 256, 64) else {
                panic!("unexpected failure for {src}");
            };
            assert_eq!(file.reparsed(), src.starts_with("await"));
            let trace = file.trace();
            let eof = trace.token(trace.checkpoint() - 1).unwrap();
            assert!(matches!(eof.kind, TokenKind::Eof));
            assert_eq!(eof.span.stop, src.len());
            assert!(matches!(run(src.as_bytes(), &file, 64), Ok(None)));
        }
    }
}

#[test]
fn earlier_or_equal_incoming_candidate_wins() {
    let src = b"enum E { #x }";
    let Ok(file) = parse_source_file(src, FileKind::Ts, 256) else {
        panic!("enum parse failed");
    };
    let parent = child(&file, Handle::Source, 0, 0).unwrap();
    let member = child(&file, parent, 2, 0).unwrap();
    let hit = evaluate(src, &file, member, &header(&file, member).unwrap(), None).unwrap();
    assert_eq!((hit.span.start, hit.span.stop), (9, 11));
    for (start, priority, end) in [
        (8, hit.priority + 1, 10),
        (9, hit.priority - 1, 10),
        (9, hit.priority, 10),
        (9, hit.priority + 1, 11),
        (10, hit.priority - 1, 11),
    ] {
        let old = Issue {
            priority,
            span: Span { start, stop: 10 },
        };
        let best = evaluate(
            src,
            &file,
            member,
            &header(&file, member).unwrap(),
            Some(old),
        )
        .unwrap();
        assert_eq!(best.span.stop, end);
    }
}

#[test]
fn file_failures_precede_checks_and_capacity_precedes_partial_issues() {
    let bad = b"enum E { #x }";
    assert!(matches!(
        read(b"/// <reference />\nenum E { #x }", FileKind::Ts, 256, 64),
        Err(Error::File(FileError::Pragma(
            PragmaIssue::InvalidReference(_)
        )))
    ));
    assert!(matches!(
        read(b"enum E { #x } )", FileKind::Ts, 256, 64),
        Err(Error::File(FileError::Parse(StageError::Parse(
            ParseError::SyntaxError { .. }
        ))))
    ));
    assert!(matches!(
        read(bad, FileKind::Ts, 0, 0),
        Err(Error::File(FileError::Parse(StageError::Parse(
            ParseError::Exhausted
        ))))
    ));
    assert!(matches!(
        read(bad, FileKind::Ts, 256, 2),
        Err(Error::Capacity)
    ));
    assert!(matches!(
        read(bad, FileKind::Ts, 256, 3),
        Err(Error::Violation(_))
    ));
}
