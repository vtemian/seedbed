use super::check_stack::{Cursor, Edge, Handle, Issue, Limit, Stack, View, earlier, walk};
use super::{FileError, FileKind, SourceFile, check_view, parse_source_file};
use crate::check::check_enum_member_check;
use crate::check::dialect::{Angle, check_angle_check, check_jsx_check};
use crate::text::Span;

pub const ENUM_MEMBER_PRIVATE_NAME: usize = 328;
pub const JSX_REPEATED_NAME: usize = 329;
pub const JSX_EMPTY_ATTRIBUTE: usize = 330;
pub const JSX_COMMA_EXPRESSION: usize = 331;
pub const ANGLE_ASSERTION: usize = 332;
pub const ANGLE_ARROW: usize = 333;

pub struct Suite<'a> {
    src: &'a [u8],
    file: &'a SourceFile,
}

impl<'a> Suite<'a> {
    #[must_use]
    pub fn new(src: &'a [u8], file: &'a SourceFile) -> Self {
        Self { src, file }
    }
}

fn record(best: Option<Issue>, priority: usize, result: Option<Span>) -> Option<Issue> {
    match result {
        Some(span) => earlier(best, Some(Issue { priority, span })),
        None => best,
    }
}

fn jsx(src: &[u8], file: &SourceFile, node: Handle, best: Option<Issue>) -> Option<Issue> {
    let hit = check_jsx_check(src, file, node);
    let best = record(best, JSX_REPEATED_NAME, hit.duplicate);
    let best = record(best, JSX_EMPTY_ATTRIBUTE, hit.empty);
    record(best, JSX_COMMA_EXPRESSION, hit.comma)
}

fn evaluate(src: &[u8], file: &SourceFile, node: Handle, best: Option<Issue>) -> Option<Issue> {
    let best = record(
        best,
        ENUM_MEMBER_PRIVATE_NAME,
        check_enum_member_check(file, node),
    );
    let best = jsx(src, file, node, best);
    let assertion = check_angle_check(file, node, Angle::Assertion);
    let best = record(best, ANGLE_ASSERTION, assertion);
    let arrow = check_angle_check(file, node, Angle::Arrow);
    record(best, ANGLE_ARROW, arrow)
}

impl View for Suite<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        check_view::next(self.file, parent, cursor)
    }

    fn visit(&self, node: Handle, _path: &Stack, best: Option<Issue>) -> Option<Issue> {
        evaluate(self.src, self.file, node, best)
    }
}

pub fn run(src: &[u8], file: &SourceFile, limit: usize) -> Result<Option<Issue>, Limit> {
    let suite = Suite::new(src, file);
    walk(&suite, limit)
}

pub enum Error {
    File(FileError),
    Capacity,
    Violation(Issue),
}

pub fn read(src: &[u8], kind: FileKind, depth: usize, limit: usize) -> Result<SourceFile, Error> {
    let file = match parse_source_file(src, kind, depth) {
        Ok(file) => file,
        Err(error) => return Err(Error::File(error)),
    };
    match run(src, &file, limit) {
        Ok(None) => Ok(file),
        Ok(Some(issue)) => Err(Error::Violation(issue)),
        Err(Limit::Capacity) => Err(Error::Capacity),
    }
}

#[cfg(test)]
#[path = "checked_tests.rs"]
mod tests;
