use super::SourceFile;
use crate::check::attribute_check::{importing, type_only};
use crate::check::import_clause_check::marked;
use crate::check::signatures::has;
use crate::parser::full::check_stack::{
    Cursor, Edge, Handle, Issue, Limit, Progress, Stack, View, earlier, walk,
};
use crate::parser::full::check_view::{Header, Tag, header, next};
use crate::parser::full::{roles, source_file};

pub const IMPORT_TYPE: usize = 352;
pub const EXPORT_STAR: usize = 353;
pub const EXPORT_NAMED: usize = 354;
pub const EXPORT_NAMESPACE: usize = 355;
pub const IMPORT_NAME: usize = 356;
pub const IMPORT_ALIAS: usize = 357;
pub const EXPORT_NAME: usize = 358;
pub const EXPORT_ALIAS: usize = 359;

fn namespace_clause(tag: Tag) -> bool {
    matches!(tag, Tag::NamespaceExport)
}

fn import_name(tag: Tag) -> bool {
    matches!(tag, Tag::ImportSpecifier)
}

fn declaration(file: &source_file::SourceFile, node: Handle, tag: Tag) -> usize {
    if importing(tag) {
        return IMPORT_TYPE;
    }
    let Some(clause) = roles::read(file, node, 55) else {
        return EXPORT_STAR;
    };
    if namespace_clause(clause.tag) {
        EXPORT_NAMESPACE
    } else {
        EXPORT_NAMED
    }
}

fn specifier(file: &source_file::SourceFile, node: Handle, tag: Tag) -> usize {
    let alias = has(file, node, 46);
    match (import_name(tag), alias) {
        (true, false) => IMPORT_NAME,
        (true, true) => IMPORT_ALIAS,
        (false, false) => EXPORT_NAME,
        (false, true) => EXPORT_ALIAS,
    }
}

pub(super) fn issue(file: &source_file::SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    let priority = if type_only(file, node, info.tag) {
        declaration(file, node, info.tag)
    } else if marked(file, node, info.tag) {
        specifier(file, node, info.tag)
    } else {
        return None;
    };
    Some(Issue {
        priority,
        span: info.span,
    })
}

struct Modules<'a> {
    file: &'a source_file::SourceFile,
}

impl View for Modules<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        next(self.file, parent, cursor)
    }

    fn visit(&self, node: Handle, _path: &Stack, progress: Progress) -> Progress {
        let hit = match header(self.file, node) {
            Some(info) => issue(self.file, node, &info),
            None => None,
        };
        Progress {
            best: earlier(progress.best, hit),
            memo: progress.memo,
        }
    }
}

pub fn run(file: &SourceFile, limit: usize) -> Result<Option<Issue>, Limit> {
    let view = Modules {
        file: &file.storage,
    };
    walk(&view, limit)
}

#[cfg(test)]
mod tests {
    use super::{Limit, run};
    use crate::full::javascript::{FileKind, SourceFile, SourceType, parse_source_file};

    fn raw(src: &str, kind: FileKind) -> SourceFile {
        let Ok(file) = parse_source_file(src.as_bytes(), kind, SourceType::Module, 128) else {
            panic!("expected a raw tree for {src}")
        };
        file
    }

    fn violation(src: &str, kind: FileKind) -> (usize, usize, usize) {
        let Ok(Some(hit)) = run(&raw(src, kind), 128) else {
            panic!("expected a type-only error for {src}")
        };
        (hit.priority, hit.span.start, hit.span.stop)
    }

    #[test]
    fn type_only_declarations_and_specifiers() {
        for (src, priority, start, stop) in [
            ("import type X from 'm'", 352, 0, 22),
            ("import type {X} from 'm';", 352, 0, 25),
            ("import type from from 'm'", 352, 0, 25),
            ("export type * from 'm'", 353, 0, 22),
            ("export type {x}", 354, 0, 15),
            ("export type * as X from 'm'", 355, 0, 27),
            ("import {type X} from 'm'", 356, 8, 14),
            ("import {type as as X} from 'm'", 357, 8, 20),
            ("export {type x}", 358, 8, 14),
            ("π;export {x,type Ω as y}", 359, 13, 25),
            ("export type {type x}", 354, 0, 20),
            ("import {type X} from 'm'; export type {Y}", 356, 8, 14),
        ] {
            for kind in [FileKind::Js, FileKind::Jsx, FileKind::Mjs, FileKind::Cjs] {
                assert_eq!(violation(src, kind), (priority, start, stop), "{src}");
            }
        }
    }

    #[test]
    fn ordinary_names() {
        for src in [
            "import type from 'm'",
            "import type, {x} from 'm'",
            "import {type} from 'm'",
            "import {type as X} from 'm'",
            "export {type as X, X as type}",
            "export * as type from 'm'",
        ] {
            for kind in [FileKind::Js, FileKind::Jsx] {
                assert!(matches!(run(&raw(src, kind), 128), Ok(None)), "{src}");
            }
        }
    }

    #[test]
    fn a_partial_walk_cannot_report_success_or_a_violation() {
        let empty = raw("", FileKind::Js);
        assert!(matches!(run(&empty, 0), Err(Limit::Capacity)));
        assert!(matches!(run(&empty, 1), Ok(None)));
        let file = raw("export type {x}", FileKind::Jsx);
        assert!(matches!(run(&file, 1), Err(Limit::Capacity)));
    }
}
