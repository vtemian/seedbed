use super::lexeme::{Name, argument, directive};
use crate::parser::full::file_text::{Glyph, units};
use crate::scanner::trivia::scan_trivia;
use crate::text::Span;
use crate::token::{Trivia, TriviaKind};

#[derive(Clone, Copy)]
pub enum Resolution {
    Absent,
    Import,
    Require,
    Invalid,
}

#[derive(Clone, Copy)]
pub enum Reference {
    NoDefaultLib,
    Types(Span, Resolution, bool),
    Lib(Span, bool),
    Path(Span, bool),
    Invalid,
}

#[derive(Clone, Copy)]
pub enum Amd {
    Module(Span),
    Dependency(Span, Option<Span>),
}

#[derive(Clone, Copy)]
pub enum Pragma {
    Reference(Span, Reference),
    Amd(Span, Amd),
}

fn equals(src: &[u8], span: Option<Span>, key: &[u8]) -> bool {
    match span {
        Some(s) => &src[s.start..s.stop] == key,
        None => false,
    }
}

fn resolution(src: &[u8], mode: Option<Span>) -> Resolution {
    if mode.is_none() || equals(src, mode, b"") {
        Resolution::Absent
    } else if equals(src, mode, b"import") {
        Resolution::Import
    } else if equals(src, mode, b"require") {
        Resolution::Require
    } else {
        Resolution::Invalid
    }
}

fn reference(src: &[u8], glyphs: &[Glyph], range: Span) -> Reference {
    if equals(src, argument(glyphs, range, b"no-default-lib"), b"true") {
        return Reference::NoDefaultLib;
    }
    let keep = equals(src, argument(glyphs, range, b"preserve"), b"true");
    if let Some(span) = argument(glyphs, range, b"types") {
        let mode = resolution(src, argument(glyphs, range, b"resolution-mode"));
        Reference::Types(span, mode, keep)
    } else if let Some(span) = argument(glyphs, range, b"lib") {
        Reference::Lib(span, keep)
    } else if let Some(span) = argument(glyphs, range, b"path") {
        Reference::Path(span, keep)
    } else {
        Reference::Invalid
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn amd_module(glyphs: &[Glyph], range: Span) -> Option<Pragma> {
    let Some(value) = argument(glyphs, range, b"name") else {
        return None;
    };
    Some(Pragma::Amd(range, Amd::Module(value)))
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn amd_dependency(glyphs: &[Glyph], range: Span) -> Option<Pragma> {
    let Some(path) = argument(glyphs, range, b"path") else {
        return None;
    };
    let name = argument(glyphs, range, b"name");
    Some(Pragma::Amd(range, Amd::Dependency(path, name)))
}

pub(super) fn one(src: &[u8], item: Trivia) -> Option<Pragma> {
    if !matches!(item.kind, TriviaKind::LineComment) {
        return None;
    }
    let glyphs = units(src, item.span, false);
    match directive(&glyphs) {
        None => None,
        Some(Name::Reference) => {
            let value = reference(src, &glyphs, item.span);
            Some(Pragma::Reference(item.span, value))
        }
        Some(Name::Module) => amd_module(&glyphs, item.span),
        Some(Name::Dependency) => amd_dependency(&glyphs, item.span),
    }
}

#[must_use]
pub fn parse_pragma(src: &[u8]) -> Option<Pragma> {
    let mut pos = 0;
    let mut found = None;
    while let Ok(Some(item)) = scan_trivia(src, pos) {
        pos = item.span.stop;
        if let Some(p) = one(src, item) {
            if found.is_some() {
                return None;
            }
            found = Some(p);
        }
    }
    found
}

#[must_use]
pub fn parse_reference_directive(item: Option<Pragma>) -> Option<Reference> {
    match item {
        Some(Pragma::Reference(_, value)) => Some(value),
        Some(Pragma::Amd(..)) | None => None,
    }
}

#[must_use]
pub fn parse_amd_directive(item: Option<Pragma>) -> Option<Amd> {
    match item {
        Some(Pragma::Amd(_, value)) => Some(value),
        Some(Pragma::Reference(..)) | None => None,
    }
}
