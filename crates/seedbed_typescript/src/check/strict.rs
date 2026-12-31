use super::flow::is_boundary;
use super::site::role;
use crate::parser::full::SourceFile;
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::parser::full::roles::read;
use crate::text::Span;

fn text(tag: Tag) -> bool {
    matches!(tag, Tag::StringLiteral)
}

fn spelled(src: &[u8], span: Span, cooked: bool) -> bool {
    if cooked {
        return spells(src, span, Spelling::Quoted, b"use strict");
    }
    spells(src, span, Spelling::Raw, b"'use strict'")
        || spells(src, span, Spelling::Raw, b"\"use strict\"")
}

enum Directive {
    Missing,
    Other,
    Strict,
}

fn directive(src: &[u8], file: &SourceFile, node: Handle, tag: Tag, cooked: bool) -> Directive {
    if matches!(tag, Tag::ExpressionStatement)
        && let Some(value) = read(file, node, 10)
        && text(value.tag)
    {
        if spelled(src, value.span, cooked) {
            return Directive::Strict;
        }
        return Directive::Other;
    }
    Directive::Missing
}

fn listed(tag: Tag) -> bool {
    matches!(tag, Tag::SourceFile | Tag::ModuleBlock | Tag::Block)
}

pub(super) fn prologue(src: &[u8], file: &SourceFile, block: Handle, cooked: bool) -> Option<Span> {
    if let Some(info) = header(file, block)
        && listed(info.tag)
    {
        return leading(src, file, block, cooked);
    }
    None
}

fn leading(src: &[u8], file: &SourceFile, block: Handle, cooked: bool) -> Option<Span> {
    let mut i = 0;
    while let Some(entry) = child(file, block, 0, i) {
        if let Some(info) = header(file, entry) {
            match directive(src, file, entry, info.tag, cooked) {
                Directive::Missing => return None,
                Directive::Strict => return Some(info.span),
                Directive::Other => {}
            }
        }
        i += 1;
    }
    None
}

enum Region {
    Class,
    Module,
    Block,
    Other,
}

fn region(tag: Tag) -> Region {
    if matches!(tag, Tag::ClassDeclaration | Tag::ClassExpression) {
        return Region::Class;
    }
    if matches!(tag, Tag::SourceFile | Tag::ModuleBlock) {
        return Region::Module;
    }
    if matches!(tag, Tag::Block) {
        return Region::Block;
    }
    Region::Other
}

fn body(file: &SourceFile, path: &Stack, start: usize) -> bool {
    if let Some(frame) = path.ancestor(start)
        && role(frame.role, 21)
        && let Some(info) = header(file, frame.parent)
    {
        return is_boundary(info.tag);
    }
    false
}

fn enters(src: &[u8], file: &SourceFile, node: Handle, path: &Stack, start: usize) -> bool {
    if let Some(info) = header(file, node) {
        return match region(info.tag) {
            Region::Class => true,
            Region::Module => prologue(src, file, node, false).is_some(),
            Region::Block => body(file, path, start) && prologue(src, file, node, false).is_some(),
            Region::Other => false,
        };
    }
    false
}

fn inherited(src: &[u8], file: &SourceFile, path: &Stack) -> bool {
    let mut i = 0;
    while i < path.depth() {
        let next = i + 1;
        if let Some(frame) = path.ancestor(i)
            && enters(src, file, frame.parent, path, next)
        {
            return true;
        }
        i = next;
    }
    false
}

pub(super) fn strict(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    external: bool,
) -> bool {
    external || enters(src, file, node, path, 0) || inherited(src, file, path)
}
