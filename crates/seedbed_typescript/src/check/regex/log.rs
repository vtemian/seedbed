use super::view::{View, range};
use crate::parser::full::check_stack::{Issue, earlier};

#[derive(Clone, Copy)]
pub(super) enum Fault {
    Expected,
    Unexpected,
    CountMinimum,
    CountOrder,
    Repetition,
    UnknownFlag,
    DuplicateFlag,
    ConflictingFlags,
    ToggleFlag,
    EmptyModifiers,
    GroupName,
    DuplicateName,
    ReferenceSyntax,
    UnknownName,
    UnknownIndex,
    NoCapture,
    ControlEscape,
    IdentityEscape,
    OctalEscape,
    ClassOctal,
    ClassDecimal,
    LegacyUnicode,
    HexDigitExpected,
    UnexpectedEnd,
    EscapeScalar,
    EscapeBrace,
    Endpoint,
    ReversedRange,
    StringComplement,
    MixedOperators,
    SetOperand,
    StringAtom,
    StringBrace,
    DoublePunctuator,
    NameMissing,
    NameInvalid,
    ValueMissing,
    ValueInvalid,
    LoneMissing,
    StringProperty,
    LoneInvalid,
    PropertyMode,
    PropertyBraces,
}

fn priority(fault: Fault) -> usize {
    match fault {
        Fault::Expected => 269,
        Fault::Unexpected => 270,
        Fault::CountMinimum => 271,
        Fault::CountOrder => 272,
        Fault::Repetition => 273,
        Fault::UnknownFlag => 274,
        Fault::DuplicateFlag => 275,
        Fault::ConflictingFlags => 276,
        Fault::ToggleFlag => 277,
        Fault::EmptyModifiers => 278,
        Fault::GroupName => 279,
        Fault::DuplicateName => 280,
        Fault::ReferenceSyntax => 281,
        Fault::UnknownName => 282,
        Fault::UnknownIndex => 283,
        Fault::NoCapture => 284,
        Fault::ControlEscape => 285,
        Fault::IdentityEscape => 286,
        Fault::OctalEscape => 287,
        Fault::ClassOctal => 288,
        Fault::ClassDecimal => 289,
        Fault::LegacyUnicode => 290,
        Fault::HexDigitExpected => 291,
        Fault::UnexpectedEnd => 292,
        Fault::EscapeScalar => 293,
        Fault::EscapeBrace => 294,
        Fault::Endpoint => 295,
        Fault::ReversedRange => 296,
        Fault::StringComplement => 297,
        Fault::MixedOperators => 298,
        Fault::SetOperand => 299,
        Fault::StringAtom => 300,
        Fault::StringBrace => 301,
        Fault::DoublePunctuator => 302,
        Fault::NameMissing => 303,
        Fault::NameInvalid => 304,
        Fault::ValueMissing => 305,
        Fault::ValueInvalid => 306,
        Fault::LoneMissing => 307,
        Fault::StringProperty => 308,
        Fault::LoneInvalid => 309,
        Fault::PropertyMode => 310,
        Fault::PropertyBraces => 311,
    }
}

pub(super) struct Log {
    prev: Option<usize>,
    pub(super) best: Option<Issue>,
}

pub(super) fn empty() -> Log {
    Log {
        prev: None,
        best: None,
    }
}

fn repeated(prev: Option<usize>, start: usize) -> bool {
    match prev {
        Some(last) => last == start,
        None => false,
    }
}

pub(super) fn note(log: &mut Log, v: &View, fault: Fault, from: usize, to: usize) {
    let span = range(v, from, to);
    if !repeated(log.prev, span.start) {
        let issue = Issue {
            priority: priority(fault),
            span,
        };
        log.best = earlier(log.best, Some(issue));
        log.prev = Some(span.start);
    }
}

pub(super) fn missing(log: &mut Log, v: &View, pos: usize) {
    note(log, v, Fault::Expected, pos, pos);
}
