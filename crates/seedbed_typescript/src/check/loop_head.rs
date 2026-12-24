use crate::check::{container, flow, operand, reference};
use crate::parser::full::check_keys::{Spelling, spells};
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Header, Tag, child, header};
use crate::parser::full::{SourceFile, roles};
use crate::text::Span;

pub struct Declarations {
    pub multiple: Option<Span>,
    pub initialized: Option<Span>,
    pub annotated: Option<Span>,
}

pub struct Waiting {
    pub context: Option<Span>,
    pub in_static: Option<Span>,
}

pub struct Hits {
    pub declarations: Declarations,
    pub async_name: Option<Span>,
    pub waiting: Waiting,
    pub destructured: Option<Span>,
}

fn initial(file: &SourceFile, node: Handle, info: &Header) -> Option<Handle> {
    if reference::iteration(info.tag) && !info.flags.ambient {
        return roles::first(file, node, 7);
    }
    None
}

fn no_declarations() -> Declarations {
    Declarations {
        multiple: None,
        initialized: None,
        annotated: None,
    }
}

fn single(file: &SourceFile, decl: Handle) -> Declarations {
    if let Some(key) = roles::read(file, decl, 4) {
        if roles::first(file, decl, 7).is_some() {
            return Declarations {
                initialized: Some(key.span),
                ..no_declarations()
            };
        }
        if roles::first(file, decl, 6).is_some() {
            return Declarations {
                annotated: Some(key.span),
                ..no_declarations()
            };
        }
    }
    no_declarations()
}

fn inspect(src: &[u8], file: &SourceFile, list: Handle) -> Declarations {
    if let Some(second) = child(file, list, 0, 1)
        && let Some(info) = header(file, second)
    {
        let multiple = operand::token_at(src, file, info.span.start);
        return Declarations {
            multiple,
            ..no_declarations()
        };
    }
    if let Some(one) = child(file, list, 0, 0) {
        return single(file, one);
    }
    no_declarations()
}

fn variable(tag: Tag) -> bool {
    matches!(tag, Tag::VariableDeclarationList)
}

fn declarations(src: &[u8], file: &SourceFile, init: Option<Handle>) -> Declarations {
    if let Some(list) = init
        && let Some(info) = header(file, list)
        && variable(info.tag)
    {
        return inspect(src, file, list);
    }
    no_declarations()
}

fn for_of(tag: Tag) -> bool {
    matches!(tag, Tag::ForOfStatement)
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

fn async_name(src: &[u8], file: &SourceFile, info: &Header, init: Option<Handle>) -> Option<Span> {
    if for_of(info.tag)
        && !info.flags.await_context
        && let Some(node) = init
        && let Some(word) = header(file, node)
        && identifier(word.tag)
        && spells(src, word.span, Spelling::Scalar, b"async")
    {
        return Some(word.span);
    }
    None
}

pub(super) fn static_block(scope: Option<Tag>) -> bool {
    matches!(scope, Some(Tag::ClassStaticBlockDeclaration))
}

pub(super) fn restricted(file: &SourceFile, path: &Stack, allowed: bool) -> bool {
    if allowed {
        return false;
    }
    !(file.indicator().is_some() && container::top_level(file, path))
}

fn waiting(file: &SourceFile, node: Handle, info: &Header, path: &Stack) -> Waiting {
    if for_of(info.tag)
        && !info.flags.ambient
        && let Some(word) = roles::read(file, node, 27)
    {
        if static_block(flow::boundary(file, path)) {
            return Waiting {
                context: None,
                in_static: Some(word.span),
            };
        }
        if restricted(file, path, info.flags.await_context) {
            return Waiting {
                context: Some(word.span),
                in_static: None,
            };
        }
    }
    Waiting {
        context: None,
        in_static: None,
    }
}

fn for_in(tag: Tag) -> bool {
    matches!(tag, Tag::ForInStatement)
}

fn literal(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::ObjectLiteralExpression | Tag::ArrayLiteralExpression
    )
}

fn pattern(tag: Tag) -> bool {
    matches!(tag, Tag::ObjectBindingPattern | Tag::ArrayBindingPattern)
}

fn destructured(file: &SourceFile, tag: Tag, init: Option<Handle>) -> Option<Span> {
    if for_in(tag)
        && let Some(node) = init
        && let Some(info) = header(file, node)
    {
        if literal(info.tag) {
            return Some(info.span);
        }
        if let Some(decl) = roles::first(file, node, 31)
            && let Some(key) = roles::read(file, decl, 4)
            && pattern(key.tag)
        {
            return Some(key.span);
        }
    }
    None
}

pub(crate) fn check_loop_head(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Hits {
    if let Some(info) = header(file, node) {
        let init = initial(file, node, &info);
        let declarations = declarations(src, file, init);
        let async_name = async_name(src, file, &info, init);
        let waiting = waiting(file, node, &info, path);
        let destructured = destructured(file, info.tag, init);
        return Hits {
            declarations,
            async_name,
            waiting,
            destructured,
        };
    }
    Hits {
        declarations: no_declarations(),
        async_name: None,
        waiting: Waiting {
            context: None,
            in_static: None,
        },
        destructured: None,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/check/loop_tests.rs"]
mod tests;
