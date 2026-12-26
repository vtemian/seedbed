use super::accessor_check::class_like;
use super::signatures::{has, identifier, signature};
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, ListMeta, Tag, Value, field, header, items};
use crate::parser::full::file_module::Word;
use crate::parser::full::roles::{first, locate, read};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub(super) mod marks;

enum Route {
    Plain,
    Applied,
    Call,
    Tagged,
    Skip,
}

fn route(tag: Tag) -> Route {
    if matches!(
        tag,
        Tag::TypeReference
            | Tag::TypeQuery
            | Tag::NewExpression
            | Tag::JsxOpeningElement
            | Tag::JsxSelfClosingElement
    ) {
        return Route::Plain;
    }
    if matches!(tag, Tag::ExpressionWithTypeArguments) {
        return Route::Applied;
    }
    if matches!(tag, Tag::CallExpression) {
        return Route::Call;
    }
    if matches!(tag, Tag::TaggedTemplateExpression) {
        return Route::Tagged;
    }
    Route::Skip
}

fn import_token(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwImport)
}

fn import_tag(tag: Tag) -> bool {
    matches!(tag, Tag::ImportKeyword)
}

fn meta_tag(tag: Tag) -> bool {
    matches!(tag, Tag::MetaProperty)
}

fn meta_allowed(src: &[u8], file: &SourceFile, expr: Handle) -> bool {
    let Some(slot) = field(file, expr, 0) else {
        return true;
    };
    let Value::Token(Some(kind)) = slot.value else {
        return true;
    };
    if import_token(kind)
        && let Some(key) = read(file, expr, 4)
    {
        return !identifier(src, &key, Word::Defer);
    }
    true
}

fn callable(src: &[u8], file: &SourceFile, expr: Handle) -> bool {
    let Some(info) = header(file, expr) else {
        return true;
    };
    if meta_tag(info.tag) {
        return meta_allowed(src, file, expr);
    }
    !import_tag(info.tag)
}

fn arguments(src: &[u8], file: &SourceFile, node: Handle, info: &Header) -> bool {
    match route(info.tag) {
        Route::Plain => true,
        Route::Applied => match read(file, node, 10) {
            Some(key) => !import_tag(key.tag),
            None => true,
        },
        Route::Call => match first(file, node, 10) {
            Some(expr) => callable(src, file, expr),
            None => true,
        },
        Route::Tagged => !info.flags.optional_chain && !has(file, node, 11),
        Route::Skip => false,
    }
}

pub(super) fn previous(pos: usize) -> usize {
    pos.saturating_sub(1)
}

fn greater(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Greater)
}

fn empty(src: &[u8], file: &SourceFile, xs: &ListMeta) -> Option<Span> {
    if xs.count != 0 {
        return None;
    }
    if let Ok(t) = scan(src, xs.span.stop, Goal::TypeDelimiter, file.kind().mode())
        && greater(t.kind)
    {
        return Some(Span {
            start: previous(xs.span.start),
            stop: t.span.stop,
        });
    }
    None
}

fn diagnose(src: &[u8], file: &SourceFile, xs: &ListMeta, params: bool) -> Option<Issue> {
    if !params && xs.trailing_comma {
        let stop = xs.span.stop;
        return Some(marks::emit_trailing_arguments(Span {
            start: previous(stop),
            stop,
        }));
    }
    if let Some(span) = empty(src, file, xs) {
        if params {
            return Some(marks::emit_empty_parameters(span));
        }
        return Some(marks::emit_empty_arguments(span));
    }
    None
}

fn group(src: &[u8], file: &SourceFile, node: Handle, role: usize, params: bool) -> Option<Issue> {
    if let Some(slot) = locate(file, node, role)
        && let Some(xs) = items(file, node, slot)
    {
        return diagnose(src, file, &xs, params);
    }
    None
}

pub(crate) fn check_angle_list(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    _path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        if class_like(info.tag) || signature(info.tag) {
            return group(src, file, node, 19, true);
        }
        if arguments(src, file, node, &info) {
            return group(src, file, node, 12, false);
        }
    }
    None
}
