use super::{Failure, FileKind, Indicator, Reparse, SourceFile, parse_source_file};
use crate::error::{LexError, ParseError};
use crate::full::StageError;
use crate::full::pragma::PragmaIssue;
use crate::token::TokenKind;

fn read(src: &str, kind: FileKind) -> SourceFile {
    let Ok(result) = parse_source_file(src.as_bytes(), kind, 256) else {
        panic!("source file failed for {src}");
    };
    assert_eq!((result.span().start, result.span().stop), (0, src.len()));
    assert_eq!(
        (result.eof().start, result.eof().stop),
        (src.len(), src.len())
    );
    assert_eq!(result.kind().ambient(), kind.ambient());
    assert_eq!(result.statements().span.start, 0);
    assert!(!result.statements().trailing_comma);
    for id in &result.statements().values {
        assert!(result.node(*id).is_some());
    }
    let log = result.trace();
    let mut pos = 0;
    for i in 0..log.checkpoint() {
        let t = log.token(i).unwrap();
        for part in &t.leading {
            assert_eq!(part.span.start, pos);
            pos = part.span.stop;
        }
        assert_eq!(t.span.start, pos);
        pos = t.span.stop;
        assert_eq!(t.kind == TokenKind::Eof, i + 1 == log.checkpoint());
    }
    assert_eq!(pos, src.len());
    assert!(log.token(log.checkpoint()).is_none());
    result
}

#[test]
fn the_statement_list_ends_before_eof_trivia() {
    for kind in [
        FileKind::Ts,
        FileKind::Tsx,
        FileKind::Mts,
        FileKind::Cts,
        FileKind::Dts,
        FileKind::Dmts,
        FileKind::Dcts,
    ] {
        let empty = read("/*π*/", kind);
        assert!(empty.statements().values.is_empty());
        assert_eq!(empty.statements().span.stop, 0);
        assert_eq!(empty.trace().checkpoint(), 1);
        assert!(empty.indicator().is_none());
        let ordinary = read("x; /*π*/\n", kind);
        assert_eq!(ordinary.statements().span.stop, 2);
        let id = ordinary.statements().values[0];
        let node = ordinary.node(id).unwrap();
        assert_eq!(node.context.ambient, kind.ambient());
        assert_eq!(ordinary.state().node(id).unwrap().span.start, 0);
        assert!(!ordinary.reparsed());
    }
}

#[test]
fn import_hints_survive_a_changed_module_indicator() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        let parsed = read("await /import.meta/ + x; await(y);", kind);
        assert!(parsed.reparsed());
        assert!(matches!(parsed.reparse(), Some(Reparse::Replace)));
        assert!(matches!(parsed.module(), Indicator::Script));
        assert!(parsed.indicator().is_none());
        assert!(parsed.possibly_contains_import_meta());
        assert!(!parsed.possibly_contains_dynamic_import());
        let log = parsed.trace();
        assert!((0..log.checkpoint()).all(|i| log.token(i).unwrap().kind != TokenKind::KwImport));
        let mixed = read("x;await(x);export {};", kind);
        assert!(matches!(mixed.reparse(), Some(Reparse::Retain)));
        assert!(matches!(mixed.module(), Indicator::Explicit));
        assert_eq!(
            mixed.node(mixed.indicator().unwrap()).unwrap().span.start,
            11
        );
        let recovery = read("await /x/;export {};", kind);
        assert!(matches!(recovery.reparse(), Some(Reparse::Replace)));
    }
}

#[test]
fn import_probes_respect_committed_left_hand_sides() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        for (src, dynamic, meta) in [
            ("import('m');", true, false),
            ("x < import.meta;", true, true),
            ("x++ < import.meta;", false, true),
            ("import.defer;", false, false),
            ("import.defer('m');", true, false),
        ] {
            let f = read(src, kind);
            assert_eq!(f.possibly_contains_dynamic_import(), dynamic, "{src}");
            assert_eq!(f.possibly_contains_import_meta(), meta, "{src}");
            assert_eq!(matches!(f.module(), Indicator::ImportMeta), meta);
        }
    }
}

#[test]
fn utf8_parse_and_pragma_errors_keep_their_priority() {
    let parser = |src: &[u8]| parse_source_file(src, FileKind::Ts, 256);
    assert!(matches!(
        parser(b") \xff"),
        Err(Failure::Parse(StageError::Parse(ParseError::Lexical(
            LexError::InvalidUtf8 { offset: 2 }
        ))))
    ));
    assert!(matches!(
        parser(b"/// <reference />\n)"),
        Err(Failure::Parse(StageError::Parse(ParseError::SyntaxError {
            offset: 18
        })))
    ));
    assert!(matches!(
        parser(b"/// <reference />\nx;"),
        Err(Failure::Pragma(PragmaIssue::InvalidReference(_)))
    ));
    assert!(matches!(
        parse_source_file(b"x;", FileKind::Ts, 0),
        Err(Failure::Parse(StageError::Parse(ParseError::Exhausted)))
    ));
}
