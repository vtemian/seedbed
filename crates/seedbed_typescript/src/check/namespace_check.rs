use super::container::owner as above;
use super::external::specifier;
use super::modifier_check::in_namespace;
use super::module_placement::flag;
use super::signatures::has;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::read;

pub(super) mod marks;

fn global_export(tag: Tag) -> bool {
    matches!(tag, Tag::NamespaceExportDeclaration)
}

fn source_file(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile)
}

fn module_block(tag: Tag) -> bool {
    matches!(tag, Tag::ModuleBlock)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn export(tag: Tag) -> bool {
    matches!(tag, Tag::ExportDeclaration)
}

fn assignment(tag: Tag) -> bool {
    matches!(tag, Tag::ExportAssignment)
}

fn named(tag: Tag) -> bool {
    matches!(tag, Tag::NamedExports)
}

fn global(file: &SourceFile, outer: Tag, info: &Header) -> Option<Issue> {
    if !source_file(outer) {
        return Some(marks::emit_nested(info.span));
    }
    if file.indicator().is_none() {
        return Some(marks::emit_script(info.span));
    }
    if !file.kind().ambient() {
        return Some(marks::emit_declaration(info.span));
    }
    None
}

fn external(file: &SourceFile, source: Handle, tag: Tag) -> Option<Issue> {
    if let Some(info) = header(file, source)
        && text(info.tag)
    {
        if export(tag) {
            return Some(marks::emit_reexport(info.span));
        }
        return Some(marks::emit_external_import(info.span));
    }
    None
}

fn local(file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if !info.flags.ambient
        && !has(file, node, 51)
        && let Some(clause) = read(file, node, 55)
        && named(clause.tag)
    {
        return Some(marks::emit_local_export(info.span));
    }
    None
}

fn member(file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if let Some(source) = specifier(file, node, info.tag) {
        return external(file, source, info.tag);
    }
    if export(info.tag) {
        return local(file, node, info);
    }
    if assignment(info.tag) {
        if flag(file, node, 1) {
            return Some(marks::emit_assignment(info.span));
        }
        return Some(marks::emit_default(info.span));
    }
    None
}

pub(crate) fn check_namespace_check(
    _src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && let Some(outer) = above(file, path, 0)
    {
        if global_export(info.tag) {
            return global(file, outer, &info);
        }
        if module_block(outer) && in_namespace(file, path, 1) {
            return member(file, node, &info);
        }
    }
    None
}
