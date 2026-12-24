use super::super::file::{FileKind, first_pass};
use super::super::file_cursor::{Cursor, advance, begin};
use super::{Selected, read_selected, select};
use crate::error::ParseError;
use crate::full::{Kind, NodeId, StageError};
use crate::token::{Goal, TokenKind};

fn selected(src: &[u8], kind: FileKind) -> Selected {
    let Ok(result) = read_selected(src, kind, 256) else {
        panic!("selection failed");
    };
    result
}

fn assert_trace(result: &Selected, len: usize) {
    let log = &result.state.log;
    let mut pos = 0;
    for i in 0..log.checkpoint() {
        let t = log.token(i).unwrap();
        for part in &t.leading {
            assert_eq!(pos, part.span.start);
            pos = part.span.stop;
        }
        assert_eq!(pos, t.span.start);
        pos = t.span.stop;
        assert_eq!(t.kind == TokenKind::Eof, i + 1 == log.checkpoint());
    }
    assert_eq!(pos, len);
    assert_eq!((result.eof.start, result.eof.stop), (len, len));
}

#[test]
fn cursor_skips_a_candidate_run_but_only_one_resumption_target_per_advance() {
    let Ok(first) = first_pass(b"a;b;c;d;e;f;", FileKind::Ts, 256) else {
        panic!("fixture");
    };
    let flags = [true, true, false, false, true, false];
    let row = begin(&flags, 0);
    assert!(matches!(row, Cursor::Reparse(2)));
    let next = |point, stop| advance(&first.entries, &flags, point, stop);
    assert!(matches!(next(row, 2), Cursor::Reparse(2)));
    assert!(matches!(next(row, 4), Cursor::Retain(2)));
    assert!(matches!(next(row, 10), Cursor::Reparse(3)));
    assert!(matches!(next(Cursor::Reparse(3), 9), Cursor::Reparse(5)));
    assert!(matches!(next(Cursor::Reparse(5), 10), Cursor::Retain(5)));
    assert!(matches!(next(Cursor::Retain(5), 12), Cursor::Done));
    assert!(matches!(begin(&[true, true], 0), Cursor::Reparse(2)));
}

#[test]
fn ordinary_files_and_declaration_files_reuse_the_first_trace() {
    for (kind, src) in [
        (FileKind::Ts, "await(x);y; // trail"),
        (FileKind::Tsx, "import('m'); await(x);"),
        (FileKind::Dts, "await(x);y;export {};"),
        (FileKind::Dmts, "await(x);y;export {};"),
        (FileKind::Dcts, "await(x);y;export {};"),
        (FileKind::Ts, "/* blank */"),
    ] {
        let result = selected(src.as_bytes(), kind);
        assert!(!result.reparsed());
        assert_eq!(result.first_replaced(), None);
        assert_eq!(result.first.len(), result.statements.values.len());
        assert_trace(&result, src.len());
    }
}

fn assert_context(result: &Selected, id: NodeId, active: bool) {
    let item = result.state.node(id).unwrap();
    assert_eq!(item.context.await_context, active);
    if active {
        let Kind::ExpressionStatement(expr) = item.kind else {
            panic!("expected expression");
        };
        assert!(matches!(
            result.state.node(expr).unwrap().kind,
            Kind::AwaitExpression(_)
        ));
    }
}

#[test]
fn rebuilding_a_mixed_file_preserves_retained_trivia_and_skips_stale_rows() {
    let src = "π; /*🍐*/ await(x); /*keep*/ y; await(z); w; export {}; // eof";
    for kind in [FileKind::Ts, FileKind::Tsx, FileKind::Mts, FileKind::Cts] {
        let result = selected(src.as_bytes(), kind);
        assert!(result.reparsed());
        assert_eq!(result.first_replaced(), Some(false));
        assert_trace(&result, src.len());
        assert_eq!(result.statements.values.len(), 6);
        for (i, id) in result.statements.values.iter().enumerate() {
            assert_context(&result, *id, i == 1 || i == 3);
        }
        let i = result.first[2].tokens.start;
        let old = result.first_trace().token(i).unwrap();
        let new = result.state.log.token(i).unwrap();
        assert_eq!(old.leading.len(), 3);
        assert_eq!(new.leading.len(), 3);
        assert_eq!(new.leading[1].span.start, old.leading[1].span.start);
    }
}

#[test]
fn crossing_a_resumption_target_continues_reparsing() {
    let src = b"await\nx;y;export {};";
    let result = selected(src, FileKind::Tsx);
    assert_eq!(result.first.len(), 4);
    assert_eq!(result.statements.values.len(), 3);
    for id in &result.statements.values {
        assert!(result.state.node(*id).unwrap().context.await_context);
    }
    assert_trace(&result, src.len());
}

#[test]
fn saved_diagnostics_only_surface_when_their_entry_is_retained() {
    let src = b"await /x/;export {};";
    let result = selected(src, FileKind::Ts);
    assert!(result.first[0].diagnostic.is_some());
    assert!(matches!(
        result.state.log.token(1).unwrap().goal,
        Goal::Regex
    ));
    assert_trace(&result, src.len());
    assert!(matches!(
        read_selected(b"await /x/;", FileKind::Ts, 256),
        Err(StageError::Parse(ParseError::SyntaxError { offset: 9 }))
    ));
}

#[test]
fn reparse_uses_its_own_depth_budget() {
    let src = b"await(x); export {};";
    let Ok(first) = first_pass(src, FileKind::Ts, 256) else {
        panic!("first pass");
    };
    assert!(matches!(
        select(src, first, 0),
        Err(StageError::Parse(ParseError::Exhausted))
    ));
}

#[test]
fn selected_tokens_differ_from_the_original_even_when_statement_boundaries_coincide() {
    let src = b"await /x/g; y; export {};";
    let result = selected(src, FileKind::Ts);
    let initial = result.first_trace();
    let final_log = &result.state.log;
    assert_eq!(result.first_replaced(), Some(true));
    assert_eq!(result.first[0].tokens.stop, 6);
    assert!(matches!(initial.token(1).unwrap().kind, TokenKind::Slash));
    assert!(matches!(final_log.token(1).unwrap().kind, TokenKind::Regex));
    assert_eq!(initial.checkpoint(), final_log.checkpoint() + 3);
    let start = result.first[1].tokens.start;
    let original = initial.token(start).unwrap();
    let retained = final_log.token(3).unwrap();
    assert_eq!(original.span.start, retained.span.start);
    assert_eq!(original.span.stop, retained.span.stop);
    assert_trace(&result, src.len());
}
