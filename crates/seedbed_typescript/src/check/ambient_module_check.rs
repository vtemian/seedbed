use super::container::owner;
use super::external::specifier;
use super::modifier_check::ambient_module;
use super::modifiers::collect;
use super::operand::token_at;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Key, Spelling, read as spelled, take};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, header};
use crate::parser::full::roles::read;

pub(super) mod marks;

fn source_file(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile)
}

fn module_block(tag: Tag) -> bool {
    matches!(tag, Tag::ModuleBlock)
}

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn import(tag: Tag) -> bool {
    matches!(tag, Tag::ImportDeclaration)
}

fn exporting(tag: Tag) -> bool {
    matches!(tag, Tag::ExportDeclaration | Tag::ExportAssignment)
}

fn surrounds(file: &SourceFile, path: &Stack, index: usize) -> bool {
    if let Some(node) = parent(path, index)
        && let Some(info) = header(file, node)
    {
        return ambient_module(file, node, &info);
    }
    false
}

fn rooted(file: &SourceFile, path: &Stack, index: usize) -> bool {
    if let Some(tag) = owner(file, path, index) {
        return source_file(tag);
    }
    false
}

fn blocked(file: &SourceFile, path: &Stack, index: usize) -> bool {
    if let Some(tag) = owner(file, path, index) {
        return module_block(tag);
    }
    false
}

fn augments(file: &SourceFile, path: &Stack, start: usize) -> bool {
    let depth = path.depth();
    if depth == start + 1 {
        return file.indicator().is_some() && rooted(file, path, start);
    }
    if depth == start + 3 {
        return file.indicator().is_none()
            && blocked(file, path, start)
            && surrounds(file, path, start + 1)
            && rooted(file, path, start + 2);
    }
    false
}

fn stars(src: &[u8], mut name: Key) -> bool {
    let mut seen = false;
    while let Some((unit, rest)) = take(src, name) {
        if unit == 42 {
            if seen {
                return true;
            }
            seen = true;
        }
        name = rest;
    }
    false
}

fn separator(unit: u32) -> bool {
    unit == 47 || unit == 92
}

fn ends(src: &[u8], name: Key) -> bool {
    match take(src, name) {
        Some((unit, _)) => separator(unit),
        None => true,
    }
}

fn letter(unit: u32) -> bool {
    matches!(unit, 65..=90 | 97..=122)
}

fn dotted(src: &[u8], rest: Key) -> bool {
    if let Some((unit, tail)) = take(src, rest)
        && unit == 46
    {
        return ends(src, tail);
    }
    ends(src, rest)
}

fn drive(src: &[u8], rest: Key) -> bool {
    if let Some((unit, tail)) = take(src, rest)
        && unit == 58
    {
        return ends(src, tail);
    }
    false
}

fn relative(src: &[u8], name: Key) -> bool {
    if let Some((unit, rest)) = take(src, name) {
        if separator(unit) {
            return true;
        }
        if unit == 46 {
            return dotted(src, rest);
        }
        if letter(unit) {
            return drive(src, rest);
        }
    }
    false
}

fn named(
    src: &[u8],
    file: &SourceFile,
    path: &Stack,
    info: &Header,
    name: &Header,
) -> Option<Issue> {
    if info.flags.global {
        if !info.flags.ambient {
            return Some(marks::emit_global(name.span));
        }
        if augments(file, path, 0) {
            return None;
        }
        return Some(marks::emit_augmentation(name.span));
    }
    if !info.flags.ambient {
        return Some(marks::emit_quoted(name.span));
    }
    if !augments(file, path, 0)
        && let Some(value) = spelled(src, name.span, Spelling::Quoted)
    {
        if stars(src, value) {
            return Some(marks::emit_pattern(name.span));
        }
        if let Some(tag) = owner(file, path, 0) {
            if !source_file(tag) {
                return Some(marks::emit_nested(name.span));
            }
            if relative(src, value) {
                return Some(marks::emit_relative(name.span));
            }
        }
    }
    None
}

fn module(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    info: &Header,
) -> Option<Issue> {
    if collect(file, node).export {
        if let Some(span) = token_at(src, file, info.span.start) {
            return Some(marks::emit_exported(span));
        }
        return None;
    }
    if let Some(name) = read(file, node, 4) {
        return named(src, file, path, info, &name);
    }
    None
}

fn augmented(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if exporting(info.tag) {
        if let Some(span) = token_at(src, file, info.span.start) {
            return Some(marks::emit_augmentation_export(span));
        }
        return None;
    }
    if (import(info.tag) || specifier(file, node, info.tag).is_some())
        && let Some(span) = token_at(src, file, info.span.start)
    {
        return Some(marks::emit_augmentation_import(span));
    }
    None
}

fn referenced(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> Option<Issue> {
    if let Some(target) = specifier(file, node, info.tag)
        && let Some(name) = header(file, target)
        && text(name.tag)
        && let Some(value) = spelled(src, name.span, Spelling::Quoted)
        && relative(src, value)
    {
        return Some(marks::emit_relative_reference(info.span));
    }
    None
}

fn contained(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    info: &Header,
) -> Option<Issue> {
    if blocked(file, path, 0)
        && let Some(outer) = parent(path, 1)
        && let Some(above) = header(file, outer)
        && ambient_module(file, outer, &above)
    {
        if augments(file, path, 2) {
            if above.flags.global {
                return augmented(src, file, node, info);
            }
            return None;
        }
        return referenced(src, file, node, info);
    }
    None
}

pub(crate) fn check_ambient_module_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        if ambient_module(file, node, &info) {
            return module(src, file, node, path, &info);
        }
        return contained(src, file, node, path, &info);
    }
    None
}
