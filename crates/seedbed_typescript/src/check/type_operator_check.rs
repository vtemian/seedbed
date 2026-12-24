use super::operand::token_at;
use super::signatures::{identifier_tag, parent};
use super::tuple::{array, grouped, operator, readonly_token, tuple};
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, Tag, Value, child, field, header};
use crate::parser::full::roles::{locate, read};
use crate::parser::full::{DeclarationKind, SourceFile};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

#[derive(Clone, Copy)]
struct Mods {
    is_static: bool,
    is_readonly: bool,
}

fn static_tag(tag: Tag) -> bool {
    matches!(tag, Tag::StaticKeyword)
}

fn readonly_tag(tag: Tag) -> bool {
    matches!(tag, Tag::ReadonlyKeyword)
}

fn add(seen: Mods, tag: Tag) -> Mods {
    Mods {
        is_static: seen.is_static || static_tag(tag),
        is_readonly: seen.is_readonly || readonly_tag(tag),
    }
}

fn collect(file: &SourceFile, node: Handle) -> Mods {
    let mut seen = Mods {
        is_static: false,
        is_readonly: false,
    };
    if let Some(slot) = locate(file, node, 2) {
        let mut i = 0;
        while let Some(h) = child(file, node, slot, i) {
            let Some(info) = header(file, h) else {
                return seen;
            };
            seen = add(seen, info.tag);
            i += 1;
        }
    }
    seen
}

fn property(file: &SourceFile, node: Handle, class: bool) -> Option<Issue> {
    let seen = collect(file, node);
    if seen.is_readonly && (!class || seen.is_static) {
        return None;
    }
    if let Some(key) = read(file, node, 4) {
        if class {
            return Some(marks::emit_class_property(key.span));
        }
        return Some(marks::emit_property(key.span));
    }
    None
}

fn declaration_list(tag: Tag) -> bool {
    matches!(tag, Tag::VariableDeclarationList)
}

fn statement(tag: Tag) -> bool {
    matches!(tag, Tag::VariableStatement)
}

fn constant(decl: Option<DeclarationKind>) -> bool {
    matches!(decl, Some(DeclarationKind::Const))
}

fn list(file: &SourceFile, path: &Stack, index: usize) -> Option<bool> {
    if let Some(a) = parent(path, index)
        && let Some(group) = header(file, a)
        && declaration_list(group.tag)
        && let Some(b) = parent(path, index + 1)
        && let Some(outer) = header(file, b)
        && statement(outer.tag)
    {
        return Some(constant(group.flags.declaration));
    }
    None
}

fn declarator(
    file: &SourceFile,
    path: &Stack,
    node: Handle,
    index: usize,
    span: Span,
) -> Option<Issue> {
    if let Some(key) = read(file, node, 4) {
        if !identifier_tag(key.tag) {
            return Some(marks::emit_binding(span));
        }
        match list(file, path, index) {
            None => return Some(marks::emit_variable(span)),
            Some(false) => return Some(marks::emit_constant(key.span)),
            Some(true) => {}
        }
    }
    None
}

enum Owner {
    Variable,
    Property,
    Field,
    Other,
}

fn owner(tag: Tag) -> Owner {
    if matches!(tag, Tag::VariableDeclaration) {
        return Owner::Variable;
    }
    if matches!(tag, Tag::PropertySignature) {
        return Owner::Property;
    }
    if matches!(tag, Tag::PropertyDeclaration) {
        return Owner::Field;
    }
    Owner::Other
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn outside(file: &SourceFile, path: &Stack, span: Span) -> Option<Issue> {
    let mut i = 0;
    while i < path.depth() {
        let Some(node) = parent(path, i) else {
            return None;
        };
        let Some(info) = header(file, node) else {
            return None;
        };
        i += 1;
        if !grouped(info.tag) {
            return match owner(info.tag) {
                Owner::Variable => declarator(file, path, node, i, span),
                Owner::Property => property(file, node, false),
                Owner::Field => property(file, node, true),
                Owner::Other => Some(marks::emit_placement(span)),
            };
        }
    }
    None
}

fn unique(word: TokenKind) -> bool {
    matches!(word, TokenKind::KwUnique)
}

fn symbol(tag: Tag) -> bool {
    matches!(tag, Tag::SymbolKeyword)
}

fn immutable(src: &[u8], file: &SourceFile, start: usize, ty: &Header) -> Option<Issue> {
    if array(ty.tag) || tuple(ty.tag) {
        return None;
    }
    if let Some(mark) = token_at(src, file, start) {
        return Some(marks::emit_readonly(mark));
    }
    None
}

pub(crate) fn check_type_operator_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && operator(info.tag)
        && let Some(slot) = field(file, node, 0)
        && let Value::Token(Some(word)) = slot.value
        && let Some(ty) = read(file, node, 6)
    {
        if readonly_token(word) {
            return immutable(src, file, info.span.start, &ty);
        }
        if unique(word) {
            if !symbol(ty.tag) {
                return Some(marks::emit_symbol(ty.span));
            }
            return outside(file, path, info.span);
        }
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/type_operator_check_tests.rs"]
mod tests;
