use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue};
use crate::parser::full::check_view::{Tag, header};
use crate::scanner::regexp::scan_regexp_literal;
use crate::text::Span;
use context::Context;
use flags::read_flags;
use log::empty;
use name::has_named_capture;
use pattern::pattern;
use view::view;

mod context;
mod escape;
mod flags;
mod groups;
mod hex;
mod log;
mod name;
mod pattern;
mod property;
mod property_data;
mod quantifier;
mod ranges;
mod set;
mod set_character;
mod view;

fn literal_problem(src: &[u8], span: Span) -> Option<Issue> {
    let Ok(Some(literal)) = scan_regexp_literal(src, span.start) else {
        return None;
    };
    if literal.span.stop != span.stop {
        return None;
    }
    let mut log = empty();
    let flags = view(src, literal.close + 1, literal.span.stop);
    let mode = read_flags(&flags, &mut log);
    let input = view(src, span.start + 1, literal.close);
    let named = has_named_capture(&input);
    let ctx = Context { input, mode, named };
    pattern(&ctx, &mut log);
    log.best
}

pub(crate) fn check_regex(src: &[u8], file: &SourceFile, node: Handle) -> Option<Issue> {
    if let Some(info) = header(file, node)
        && matches!(info.tag, Tag::RegularExpressionLiteral)
    {
        return literal_problem(src, info.span);
    }
    None
}
