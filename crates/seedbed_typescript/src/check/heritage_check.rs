use super::accessor_check::class_like;
use super::angle_list::previous;
use super::name_chain::{self, Mode};
use super::operand;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{ListMeta, Tag, Value, child, field, header, items};
use crate::parser::full::roles::{first, locate};
use crate::text::Span;
use crate::token::TokenKind;

pub(super) mod marks;

fn is_clause(tag: Tag) -> bool {
    matches!(tag, Tag::HeritageClause)
}

fn applied(tag: Tag) -> bool {
    matches!(tag, Tag::ExpressionWithTypeArguments)
}

fn interface(tag: Tag) -> bool {
    matches!(tag, Tag::InterfaceDeclaration)
}

fn extends_token(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::KwExtends)
}

fn import_tag(tag: Tag) -> bool {
    matches!(tag, Tag::ImportKeyword)
}

fn keyword(file: &SourceFile, node: Handle, tag: Tag) -> Option<bool> {
    if is_clause(tag)
        && let Some(entry) = field(file, node, 0)
        && let Value::Token(Some(kind)) = entry.value
    {
        return Some(extends_token(kind));
    }
    None
}

#[derive(Clone, Copy)]
struct Prior {
    any: bool,
    repeated: bool,
}

fn remember(file: &SourceFile, node: Handle, tag: Tag, word: bool, prior: Prior) -> Prior {
    let repeated = match keyword(file, node, tag) {
        Some(found) => prior.repeated || found == word,
        None => prior.repeated,
    };
    Prior {
        any: true,
        repeated,
    }
}

fn earlier_clauses(file: &SourceFile, owner: Handle, start: usize, word: bool) -> Prior {
    let mut seen = Prior {
        any: false,
        repeated: false,
    };
    let Some(slot) = locate(file, owner, 67) else {
        return seen;
    };
    let mut i = 0;
    while let Some(node) = child(file, owner, slot, i) {
        let Some(info) = header(file, node) else {
            break;
        };
        if info.span.start >= start {
            break;
        }
        seen = remember(file, node, info.tag, word, seen);
        i += 1;
    }
    seen
}

#[derive(Clone, Copy)]
enum Stage {
    RepeatExtends,
    LateExtends,
    RepeatImplements,
    InterfaceImplements,
    OneBase,
    Common,
}

fn stage(tag: Tag, word: bool, seen: Prior) -> Stage {
    if word {
        if seen.repeated {
            return Stage::RepeatExtends;
        }
        if class_like(tag) {
            if seen.any {
                return Stage::LateExtends;
            }
            return Stage::OneBase;
        }
    } else {
        if interface(tag) {
            return Stage::InterfaceImplements;
        }
        if seen.repeated {
            return Stage::RepeatImplements;
        }
    }
    Stage::Common
}

fn common(xs: &ListMeta) -> Option<Issue> {
    if xs.trailing_comma {
        let stop = xs.span.stop;
        return Some(marks::emit_trailing_comma(Span {
            start: previous(stop),
            stop,
        }));
    }
    if xs.count == 0 {
        return Some(marks::emit_empty(Span {
            start: xs.span.start,
            stop: xs.span.start,
        }));
    }
    None
}

fn one_base(src: &[u8], file: &SourceFile, node: Handle, xs: &ListMeta) -> Option<Issue> {
    if let Some(second) = child(file, node, 1, 1) {
        if let Some(base) = header(file, second)
            && let Some(range) = operand::token_at(src, file, base.span.start)
        {
            return Some(marks::emit_multiple_bases(range));
        }
        return None;
    }
    common(xs)
}

#[derive(Clone, Copy)]
struct Lead {
    node: Handle,
    start: usize,
    word: bool,
}

fn finish(
    src: &[u8],
    file: &SourceFile,
    lead: Lead,
    xs: &ListMeta,
    action: Stage,
) -> Option<Issue> {
    let span = Span {
        start: lead.start,
        stop: xs.span.start,
    };
    match action {
        Stage::RepeatExtends => Some(marks::emit_repeat_extends(span)),
        Stage::LateExtends => Some(marks::emit_late_extends(span)),
        Stage::RepeatImplements => Some(marks::emit_repeat_implements(span)),
        Stage::InterfaceImplements => Some(marks::emit_interface_implements(span)),
        Stage::OneBase => one_base(src, file, lead.node, xs),
        Stage::Common => common(xs),
    }
}

fn clause(src: &[u8], file: &SourceFile, lead: Lead, outer: Handle) -> Option<Issue> {
    if let Some(owner) = header(file, outer)
        && let Some(xs) = items(file, lead.node, 1)
    {
        let prior = earlier_clauses(file, outer, lead.start, lead.word);
        let action = stage(owner.tag, lead.word, prior);
        return finish(src, file, lead, &xs, action);
    }
    None
}

fn policy(tag: Tag, word: bool) -> Option<bool> {
    if !word && class_like(tag) {
        return Some(true);
    }
    if word && interface(tag) {
        return Some(false);
    }
    None
}

fn context(file: &SourceFile, path: &Stack) -> Option<bool> {
    if let Some(clause) = parent(path, 0)
        && let Some(outer) = parent(path, 1)
        && let Some(info) = header(file, clause)
        && let Some(word) = keyword(file, clause, info.tag)
        && let Some(owner) = header(file, outer)
    {
        return policy(owner.tag, word);
    }
    None
}

fn report(
    src: &[u8],
    file: &SourceFile,
    expr: Handle,
    optional: bool,
    implementation: bool,
) -> Option<Issue> {
    if (optional || !name_chain::valid(file, expr, Mode::Entity))
        && let Some(span) = operand::span(src, file, expr)
    {
        if implementation {
            return Some(marks::emit_implements_name(span));
        }
        return Some(marks::emit_extends_name(span));
    }
    None
}

fn element(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
    range: Span,
) -> Option<Issue> {
    if let Some(expr) = first(file, node, 10)
        && let Some(info) = header(file, expr)
    {
        if import_tag(info.tag) && items(file, node, 1).is_some() {
            return Some(marks::emit_invalid_import(range));
        }
        if let Some(implementation) = context(file, path) {
            return report(src, file, expr, info.flags.optional_chain, implementation);
        }
    }
    None
}

pub(crate) fn check_heritage_check(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    path: &Stack,
) -> Option<Issue> {
    if let Some(info) = header(file, node) {
        if is_clause(info.tag) {
            if let Some(outer) = parent(path, 0)
                && let Some(word) = keyword(file, node, info.tag)
            {
                return clause(
                    src,
                    file,
                    Lead {
                        node,
                        start: info.span.start,
                        word,
                    },
                    outer,
                );
            }
            return None;
        }
        if applied(info.tag) {
            return element(src, file, node, path, info.span);
        }
    }
    None
}

#[cfg(test)]
#[path = "../../tests/unit/check/heritage_tests.rs"]
mod tests;
