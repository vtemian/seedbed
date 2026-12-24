use super::check_stack::{Cursor, Edge, Handle, Issue, Limit, Stack, View, earlier, walk};
use super::{FileError, FileKind, SourceFile, check_view, parse_source_file};
use crate::check::check_enum_member_check;

pub const ENUM_MEMBER_PRIVATE_NAME: usize = 328;

pub struct Suite<'a> {
    file: &'a SourceFile,
}

impl<'a> Suite<'a> {
    #[must_use]
    pub fn new(_src: &[u8], file: &'a SourceFile) -> Self {
        Self { file }
    }
}

fn evaluate(file: &SourceFile, node: Handle, best: Option<Issue>) -> Option<Issue> {
    let Some(span) = check_enum_member_check(file, node) else {
        return best;
    };
    let hit = Issue {
        priority: ENUM_MEMBER_PRIVATE_NAME,
        span,
    };
    earlier(best, Some(hit))
}

impl View for Suite<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        check_view::next(self.file, parent, cursor)
    }

    fn visit(&self, node: Handle, _path: &Stack, best: Option<Issue>) -> Option<Issue> {
        evaluate(self.file, node, best)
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
