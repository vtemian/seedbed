use crate::check::jump;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Stack};
use crate::parser::full::check_view::{Tag, child, header};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

pub struct Returns {
    pub outside: Option<Span>,
    pub in_static: Option<Span>,
    pub setter: Option<Span>,
}

pub(super) fn word(src: &[u8], file: &SourceFile, pos: usize, kind: TokenKind) -> Option<Span> {
    if let Ok(t) = scan(src, pos, Goal::Normal, file.kind().mode())
        && t.kind == kind
    {
        return Some(t.span);
    }
    None
}

fn default_range(src: &[u8], file: &SourceFile, pos: usize) -> Option<Span> {
    if let Some(start) = word(src, file, pos, TokenKind::KwDefault)
        && let Some(end) = word(src, file, start.stop, TokenKind::Colon)
    {
        return Some(Span {
            start: start.start,
            stop: end.stop,
        });
    }
    None
}

fn is_default(tag: Tag) -> bool {
    matches!(tag, Tag::DefaultClause)
}

fn second(file: &SourceFile, node: Handle) -> Option<usize> {
    let mut i = 0;
    let mut seen = false;
    while let Some(clause) = child(file, node, 0, i) {
        if let Some(info) = header(file, clause)
            && is_default(info.tag)
        {
            if seen {
                return Some(info.span.start);
            }
            seen = true;
        }
        i += 1;
    }
    None
}

fn case_block(tag: Tag) -> bool {
    matches!(tag, Tag::CaseBlock)
}

pub(crate) fn check_switch(src: &[u8], file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node)
        && case_block(info.tag)
        && let Some(pos) = second(file, node)
    {
        return default_range(src, file, pos);
    }
    None
}

fn throwing(tag: Tag) -> bool {
    matches!(tag, Tag::ThrowStatement)
}

fn identifier(tag: Tag) -> bool {
    matches!(tag, Tag::Identifier)
}

pub(crate) fn check_throw(file: &SourceFile, node: Handle) -> Option<Span> {
    if let Some(info) = header(file, node)
        && throwing(info.tag)
        && !info.flags.ambient
        && let Some(expr) = child(file, node, 0, 0)
        && let Some(value) = header(file, expr)
        && identifier(value.tag)
        && value.span.start == value.span.stop
    {
        return Some(value.span);
    }
    None
}

pub(super) fn is_boundary(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::FunctionDeclaration
            | Tag::FunctionExpression
            | Tag::ArrowFunction
            | Tag::Constructor
            | Tag::MethodDeclaration
            | Tag::GetAccessor
            | Tag::SetAccessor
            | Tag::ClassStaticBlockDeclaration
    )
}

pub(super) fn boundary(file: &SourceFile, path: &Stack) -> Option<Tag> {
    let mut i = 0;
    while i < path.depth() {
        if let Some(frame) = path.ancestor(i)
            && let Some(info) = header(file, frame.parent)
            && is_boundary(info.tag)
        {
            return Some(info.tag);
        }
        i += 1;
    }
    None
}

fn returning(tag: Tag) -> bool {
    matches!(tag, Tag::ReturnStatement)
}

fn static_block(scope: Option<Tag>) -> bool {
    matches!(scope, Some(Tag::ClassStaticBlockDeclaration))
}

fn setter(scope: Option<Tag>) -> bool {
    matches!(scope, Some(Tag::SetAccessor))
}

fn value_gate(scope: Option<Tag>, value: bool) -> bool {
    setter(scope) && value
}

fn choose(enabled: bool, range: Option<Span>) -> Option<Span> {
    if enabled { range } else { None }
}

fn classify(scope: Option<Tag>, value: bool, range: Option<Span>) -> Returns {
    Returns {
        outside: choose(scope.is_none(), range),
        in_static: choose(static_block(scope), range),
        setter: choose(value_gate(scope, value), range),
    }
}

fn returns(src: &[u8], file: &SourceFile, node: Handle, path: &Stack) -> Returns {
    if let Some(info) = header(file, node)
        && returning(info.tag)
        && !info.flags.ambient
    {
        let scope = boundary(file, path);
        let value = child(file, node, 0, 0).is_some();
        let range = word(src, file, info.span.start, TokenKind::KwReturn);
        return classify(scope, value, range);
    }
    Returns {
        outside: None,
        in_static: None,
        setter: None,
    }
}

pub struct Control {
    pub jumps: jump::Slots,
    pub returns: Returns,
}

pub struct Labels {
    pub duplicate: Option<Span>,
    pub break_target: Option<Span>,
    pub continue_target: Option<Span>,
}

pub(crate) fn check_control_flow(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Control {
    let jumps = jump::collect(src, file, node, path);
    let returns = returns(src, file, node, path);
    Control { jumps, returns }
}

pub(crate) fn check_labels(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    control: &Control,
) -> Labels {
    let duplicate = jump::duplicate(src, file, node, path);
    Labels {
        duplicate,
        break_target: control.jumps.break_target,
        continue_target: control.jumps.continue_target,
    }
}

#[cfg(test)]
#[path = "../../tests/unit/check/flow_tests.rs"]
mod tests;
