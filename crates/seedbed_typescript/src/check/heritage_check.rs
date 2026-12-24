use super::accessor_check::class_like;
use super::angle_list::previous;
use super::name_chain::{self, Mode};
use super::operand;
use super::signatures::parent;
use crate::parser::full::SourceFile;
use crate::parser::full::check_stack::{Handle, Issue, Stack};
use crate::parser::full::check_view::{Header, ListMeta, Tag, Value, child, field, header, items};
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
            return seen;
        };
        if info.span.start >= start {
            return seen;
        }
        seen = remember(file, node, info.tag, word, seen);
        i += 1;
    }
    seen
}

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
