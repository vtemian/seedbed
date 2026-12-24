use super::{Failure, FileKind, Indicator, PragmaIssue, Reparse, StageError, read_choices};
use crate::error::ParseError;

#[test]
fn distinguishes_script_and_both_module_indicators() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        assert!(matches!(
            read_choices(b"import('m');", kind, 256),
            Ok((Indicator::Script, None))
        ));
        assert!(matches!(
            read_choices(b"function f(){ return import.meta; }", kind, 256),
            Ok((Indicator::ImportMeta, None))
        ));
        assert!(matches!(
            read_choices(b"import.meta; export {};", kind, 256),
            Ok((Indicator::Explicit, None))
        ));
    }
}

#[test]
fn first_decision_and_final_module_status_are_independent() {
    for kind in [FileKind::Ts, FileKind::Tsx] {
        assert!(matches!(
            read_choices(b"x;await(x);export {};", kind, 256),
            Ok((Indicator::Explicit, Some(Reparse::Retain)))
        ));
        assert!(matches!(
            read_choices(b"await(x);export {};", kind, 256),
            Ok((Indicator::Explicit, Some(Reparse::Replace)))
        ));
        assert!(matches!(
            read_choices(b"await /import.meta/ + x; await(y);", kind, 256),
            Ok((Indicator::Script, Some(Reparse::Replace)))
        ));
        assert!(matches!(
            read_choices(b"await /x/;export {};", kind, 256),
            Ok((Indicator::Explicit, Some(Reparse::Replace)))
        ));
    }
    assert!(matches!(
        read_choices(b"await(x);export {};", FileKind::Dts, 256),
        Ok((Indicator::Explicit, None))
    ));
}

#[test]
fn parser_failures_precede_pragma_failures() {
    assert!(matches!(
        read_choices(b"/// <reference />\n)", FileKind::Ts, 256),
        Err(Failure::Parse(StageError::Parse(ParseError::SyntaxError {
            offset: 18
        })))
    ));
    assert!(matches!(
        read_choices(b"/// <reference />\nx;", FileKind::Ts, 256),
        Err(Failure::Pragma(PragmaIssue::InvalidReference(_)))
    ));
    assert!(matches!(
        read_choices(b"export {};", FileKind::Ts, 0),
        Err(Failure::Parse(StageError::Parse(ParseError::Exhausted)))
    ));
    assert!(matches!(
        read_choices(b"x;\xff", FileKind::Ts, 256),
        Err(Failure::Parse(StageError::Parse(ParseError::Lexical(_))))
    ));
}
