use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue};
use crate::parser::full::check_view::{Tag, Value, field, header, items};
use crate::parser::full::roles::read;
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

enum Route {
    Docs,
    Mark,
    Dotted,
    Other,
}

fn route(tag: Tag) -> Route {
    if matches!(
        tag,
        Tag::JSDocAllType | Tag::JSDocUnknownType | Tag::JSDocFunctionType | Tag::JSDocVariadicType
    ) {
        return Route::Docs;
    }
    if matches!(tag, Tag::JSDocNullableType | Tag::JSDocNonNullableType) {
        return Route::Mark;
    }
    if matches!(tag, Tag::TypeReference) {
        return Route::Dotted;
    }
    Route::Other
}

fn mark(file: &SourceFile, node: Handle, span: Span) -> Option<Issue> {
    if let Some(slot) = field(file, node, 1)
        && let Value::Flag(postfix) = slot.value
    {
        let priority = if postfix { 326 } else { 325 };
        return Some(Issue { priority, span });
    }
    None
}

fn dot(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Dot)
}

fn scan_dot(src: &[u8], file: &SourceFile, stop: usize) -> Option<Issue> {
    if let Ok(item) = scan(src, stop, Goal::Normal, file.kind().mode())
        && dot(item.kind)
    {
        return Some(Issue {
            priority: 327,
            span: item.span,
        });
    }
    None
}

fn dotted(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if items(file, node, 1).is_some()
        && let Some(head) = read(file, node, 17)
    {
        return scan_dot(src, file, head.span.stop);
    }
    None
}

pub(crate) fn check_jsdoc_type_check(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        return match route(info.tag) {
            Route::Docs => Some(Issue {
                priority: 324,
                span: info.span,
            }),
            Route::Mark => mark(file, node, info.span),
            Route::Dotted => dotted(src, file, node),
            Route::Other => None,
        };
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/jsdoc_type_check_tests.rs"]
mod tests;
