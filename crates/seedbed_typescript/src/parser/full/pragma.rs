pub mod entry;
mod lexeme;

use alloc::vec::Vec;

use self::entry::{Amd, Pragma, Reference, Resolution};
use crate::scanner::trivia::scan_trivia;
use crate::text::Span;
use crate::token::Trivia;

#[derive(Clone, Copy)]
pub enum PragmaIssue {
    InvalidReference(Span),
    InvalidMode(Span),
    DuplicateModule(Span),
}

#[derive(Clone, Copy)]
enum Directive {
    Reference(Option<PragmaIssue>),
    ModuleName(Span, bool),
}

fn reference_issue(range: Span, value: Reference) -> Option<PragmaIssue> {
    match value {
        Reference::Invalid => Some(PragmaIssue::InvalidReference(range)),
        Reference::Types(span, Resolution::Invalid, _) => Some(PragmaIssue::InvalidMode(span)),
        Reference::NoDefaultLib
        | Reference::Types(..)
        | Reference::Lib(..)
        | Reference::Path(..) => None,
    }
}

fn project(item: Option<Pragma>) -> Option<Directive> {
    match item {
        Some(Pragma::Reference(range, value)) => {
            Some(Directive::Reference(reference_issue(range, value)))
        }
        Some(Pragma::Amd(range, Amd::Module(name))) => {
            Some(Directive::ModuleName(range, name.start < name.stop))
        }
        Some(Pragma::Amd(_, Amd::Dependency(..))) | None => None,
    }
}

fn read(src: &[u8], item: Trivia) -> Option<Directive> {
    project(entry::one(src, item))
}

fn remember(entries: &mut Vec<Directive>, value: Option<Directive>) {
    if let Some(entry) = value {
        entries.push(entry);
    }
}

fn collect(src: &[u8]) -> Vec<Directive> {
    let mut entries = Vec::new();
    let mut pos = 0;
    while let Ok(Some(item)) = scan_trivia(src, pos) {
        pos = item.span.stop;
        remember(&mut entries, read(src, item));
    }
    entries
}

fn transition(entry: Directive, modules: bool, named: bool) -> (bool, Option<PragmaIssue>) {
    match entry {
        Directive::Reference(issue) => (named, if modules { None } else { issue }),
        Directive::ModuleName(span, value) => {
            if modules && named {
                (value, Some(PragmaIssue::DuplicateModule(span)))
            } else {
                (value, None)
            }
        }
    }
}

fn record(out: &mut Vec<PragmaIssue>, issue: Option<PragmaIssue>) {
    if let Some(found) = issue {
        out.push(found);
    }
}

fn emit(entries: &[Directive], modules: bool, out: &mut Vec<PragmaIssue>) {
    let mut pos = 0;
    let mut named = false;
    while pos < entries.len() {
        let (value, issue) = transition(entries[pos], modules, named);
        named = value;
        record(out, issue);
        pos += 1;
    }
}

fn modules_first(entries: &[Directive]) -> bool {
    !entries.is_empty() && matches!(entries[0], Directive::ModuleName(..))
}

#[must_use]
pub fn issues(src: &[u8]) -> Vec<PragmaIssue> {
    let entries = collect(src);
    let mut out = Vec::new();
    let modules = modules_first(&entries);
    emit(&entries, modules, &mut out);
    emit(&entries, !modules, &mut out);
    out
}

#[must_use]
pub fn first(src: &[u8]) -> Option<PragmaIssue> {
    let all = issues(src);
    if all.is_empty() { None } else { Some(all[0]) }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/pragma/entry_tests.rs"]
mod entry_tests;
#[cfg(test)]
#[path = "../../../tests/unit/parser/full/pragma/tests.rs"]
mod tests;
