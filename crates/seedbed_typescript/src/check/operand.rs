use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::Handle;
use crate::parser::full::check_view::{Tag, child, header};
use crate::scanner::scan;
use crate::scanner::space::scan_line_terminator;
use crate::text::Span;
use crate::token::Goal;

enum Route {
    Function,
    Class,
    Yield,
    Satisfies,
    Arrow,
    Whole,
}

fn route(tag: Tag) -> Route {
    if matches!(tag, Tag::FunctionExpression) {
        return Route::Function;
    }
    if matches!(tag, Tag::ClassExpression) {
        return Route::Class;
    }
    if matches!(tag, Tag::YieldExpression) {
        return Route::Yield;
    }
    if matches!(tag, Tag::SatisfiesExpression) {
        return Route::Satisfies;
    }
    if matches!(tag, Tag::ArrowFunction) {
        return Route::Arrow;
    }
    Route::Whole
}

pub(super) fn token_at(src: &[u8], file: &SourceFile, pos: usize) -> Option<Span> {
    if let Ok(item) = scan(src, pos, Goal::Normal, file.kind().mode()) {
        return Some(item.span);
    }
    None
}

fn named(src: &[u8], file: &SourceFile, node: Handle, slot: usize, start: usize) -> Option<Span> {
    if let Some(key) = child(file, node, slot, 0)
        && let Some(info) = header(file, key)
    {
        return Some(info.span);
    }
    token_at(src, file, start)
}

fn satisfies(src: &[u8], file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(expr) = child(file, node, 0, 0)
        && let Some(info) = header(file, expr)
    {
        return token_at(src, file, info.span.stop);
    }
    None
}

fn line_end(src: &[u8], mut start: usize, stop: usize, fallback: usize) -> usize {
    while start < stop {
        if scan_line_terminator(src, start).is_some() {
            return start;
        }
        start += 1;
    }
    fallback
}

fn block(tag: Tag) -> bool {
    matches!(tag, Tag::Block)
}

fn arrow(src: &[u8], file: &SourceFile, node: Handle, range: Span) -> Option<Span> {
    if let Some(body) = child(file, node, 5, 0)
        && let Some(info) = header(file, body)
    {
        if !block(info.tag) {
            return Some(range);
        }
        if let Some(marker) = child(file, node, 4, 0)
            && let Some(token) = header(file, marker)
        {
            let stop = line_end(src, token.span.stop, info.span.stop, range.stop);
            return Some(Span {
                start: range.start,
                stop,
            });
        }
    }
    None
}

pub(crate) fn span(src: &[u8], file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node) {
        match route(info.tag) {
            Route::Function => named(src, file, node, 2, info.span.start),
            Route::Class => named(src, file, node, 1, info.span.start),
            Route::Yield => token_at(src, file, info.span.start),
            Route::Satisfies => satisfies(src, file, node),
            Route::Arrow => arrow(src, file, node, info.span),
            Route::Whole => Some(info.span),
        }
    } else {
        None
    }
}
