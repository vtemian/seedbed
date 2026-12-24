use super::StageError;
use super::file::FileKind;
use super::file_module::{Indicator, parse_external_module_indicator};
use super::file_reparse::{Selected, read_selected};
use super::pragma::{self, PragmaIssue};

#[derive(Clone, Copy)]
pub enum Reparse {
    Retain,
    Replace,
}

#[must_use]
pub fn parse_reparse_module(selected: &Selected) -> Option<Reparse> {
    match selected.first_replaced() {
        Some(true) => Some(Reparse::Replace),
        Some(false) => Some(Reparse::Retain),
        None => None,
    }
}

pub enum Failure {
    Parse(StageError),
    Pragma(PragmaIssue),
}

pub(super) fn accepted(src: &[u8], kind: FileKind, depth: usize) -> Result<Selected, Failure> {
    let selected = match read_selected(src, kind, depth) {
        Ok(selected) => selected,
        Err(error) => return Err(Failure::Parse(error)),
    };
    if let Some(issue) = pragma::first(src) {
        return Err(Failure::Pragma(issue));
    }
    Ok(selected)
}

pub fn read_choices(
    src: &[u8],
    kind: FileKind,
    depth: usize,
) -> Result<(Indicator, Option<Reparse>), Failure> {
    match accepted(src, kind, depth) {
        Err(why) => Err(why),
        Ok(selected) => {
            let (indicator, _) = parse_external_module_indicator(src, &selected);
            Ok((indicator, parse_reparse_module(&selected)))
        }
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/file_operation_tests.rs"]
mod tests;
