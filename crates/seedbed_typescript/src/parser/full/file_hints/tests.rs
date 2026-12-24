use super::super::file::{FileKind, FirstPass, first_pass, request};
use super::{Batch, StageError, candidates, import_dot, probe, source_hints};
use crate::ParseError;

fn read(src: &str, kind: FileKind) -> FirstPass {
    let Ok(result) = first_pass(src.as_bytes(), kind, 160) else {
        panic!("first pass rejected {src}");
    };
    result
}

fn check(src: &str, kind: FileKind, expected: (bool, bool)) {
    let pass = read(src, kind);
    let len = pass.state.log.checkpoint();
    let Ok(found) = source_hints(src.as_bytes(), &pass, 160) else {
        panic!("incomplete import hints for {src}");
    };
    assert_eq!((found.dynamic, found.import_meta), expected, "{src}");
    assert_eq!(pass.state.log.checkpoint(), len);
}

#[test]
fn hints_come_from_reachable_nodes_of_the_first_pass() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for (src, expected) in [
            ("", (false, false)),
            ("obj.import; ({import: 1});", (false, false)),
            ("import 'm';", (false, false)),
            ("import('m');", (true, false)),
            ("type T = typeof import('m').N;", (true, false)),
            ("await /import.meta/ + x; await(y);", (false, true)),
            ("function f(){ return import.unknown; }", (false, true)),
            ("import.defer;", (false, false)),
            ("import.defer?.('m');", (false, false)),
            (r"import.de\u0066er<T>();", (true, false)),
            ("import.defer<<T>()=>T>('m');", (false, false)),
            ("import.defer< <T>()=>T>('m');", (true, false)),
            ("import.meta; import('m');", (true, true)),
        ] {
            check(src, kind, expected);
        }
    }
}

#[test]
fn only_a_committed_left_hand_side_stop_opens_a_probe() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for (src, expected) in [
            ("x < import.meta;", (true, true)),
            ("x < import.defer;", (true, false)),
            ("x > import.meta;", (false, true)),
            ("x++ < import.meta;", (false, true)),
            ("x as string < import.meta;", (false, true)),
            ("x!.f() /*π*/ < import . meta;", (true, true)),
            ("(x++) < import.meta;", (true, true)),
            ("x < T; y > import.meta;", (false, true)),
        ] {
            check(src, kind, expected);
        }
    }
}

#[test]
fn syntax_failure_uses_the_dot_offset_of_the_same_element() {
    let src = "x < import /*π*/ . meta; y > import.meta;";
    let pass = read(src, FileKind::Ts);
    let [a, b] = pass.entries.as_slice() else {
        panic!("expected two statements")
    };
    let log = &pass.state.log;
    let offset = src.find('.').unwrap();
    assert_eq!(candidates(log, a.tokens), (true, true));
    assert_eq!(candidates(log, b.tokens), (true, false));
    assert!(import_dot(log, a.tokens, offset));
    assert!(!import_dot(log, a.tokens, offset - 1));
    assert!(!import_dot(log, b.tokens, offset));
    assert!(log.slot(a.tokens.start).unwrap().left);
}

#[test]
fn type_argument_hits_require_committed_import_type_marks() {
    for (src, expected) in [
        ("x<T>();", false),
        ("x<import('m')>();", true),
        ("x<typeof import('m').T>();", true),
    ] {
        let pass = read(src, FileKind::Ts);
        let range = pass.entries[0].tokens;
        let first = Batch {
            kind: pass.kind,
            log: &pass.state.log,
            entries: &pass.entries,
        };
        let q = request(pass.kind, 1, 160, false);
        assert!(matches!(probe(src.as_bytes(), first, range, q), Ok(b) if b == expected));
        assert!(matches!(
            probe(
                src.as_bytes(),
                first,
                range,
                request(pass.kind, 1, 0, false)
            ),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }
}
