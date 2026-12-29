use super::{Frame, StatementFrame, Step, arrow_probe, failed, variable_statement};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::full::{Context, Request};
use crate::parser::named::property_word;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Mode, Token, TokenKind};

fn exported(k: TokenKind) -> bool {
    matches!(
        k,
        TokenKind::Equal
            | TokenKind::Star
            | TokenKind::LeftBrace
            | TokenKind::KwDefault
            | TokenKind::KwAs
            | TokenKind::At
    )
}

fn named(context: Context, next: &Token) -> bool {
    !next.preceding_line_break() && arrow_probe::name(context, next.kind)
}

fn follows_export(src: Input<'_, '_>, mode: Mode, ctx: Context, next: &Token) -> bool {
    if exported(next.kind) {
        return true;
    }
    if next.kind != TokenKind::KwType {
        return false;
    }
    match scan(src, next.span.stop, Goal::Normal, mode) {
        Ok(t) => exported(t.kind) || named(ctx, &t),
        Err(_) => false,
    }
}

fn skip_prefix(kind: TokenKind, next: &Token) -> bool {
    if matches!(
        kind,
        TokenKind::KwAbstract
            | TokenKind::KwAccessor
            | TokenKind::KwAsync
            | TokenKind::KwPrivate
            | TokenKind::KwProtected
            | TokenKind::KwPublic
            | TokenKind::KwReadonly
    ) {
        !next.preceding_line_break()
    } else if kind == TokenKind::KwDeclare {
        !next.preceding_line_break() && next.kind != TokenKind::KwType
    } else if kind == TokenKind::KwExport {
        !exported(next.kind) && next.kind != TokenKind::KwType
    } else {
        kind == TokenKind::KwStatic
    }
}

enum Route {
    Direct,
    Named,
    Ambient,
    Export,
    Namespace,
    Global,
    Import,
    Variable,
}

fn route(kind: TokenKind) -> Route {
    if matches!(
        kind,
        TokenKind::KwFunction | TokenKind::KwClass | TokenKind::KwEnum | TokenKind::KwConst
    ) {
        Route::Direct
    } else if matches!(kind, TokenKind::KwType | TokenKind::KwInterface) {
        Route::Named
    } else if kind == TokenKind::KwDeclare {
        Route::Ambient
    } else if kind == TokenKind::KwExport {
        Route::Export
    } else if matches!(kind, TokenKind::KwModule | TokenKind::KwNamespace) {
        Route::Namespace
    } else if kind == TokenKind::KwGlobal {
        Route::Global
    } else if kind == TokenKind::KwImport {
        Route::Import
    } else {
        Route::Variable
    }
}

fn terminal(src: Input<'_, '_>, mode: Mode, q: Request, kind: TokenKind, next: &Token) -> bool {
    match route(kind) {
        Route::Direct => true,
        Route::Named => named(q.context, next),
        Route::Ambient => !next.preceding_line_break() && next.kind == TokenKind::KwType,
        Route::Export => follows_export(src, mode, q.context, next),
        Route::Namespace => {
            !next.preceding_line_break()
                && (arrow_probe::name(q.context, next.kind)
                    || next.kind == TokenKind::StringLiteral)
        }
        Route::Global => matches!(
            next.kind,
            TokenKind::LeftBrace | TokenKind::Identifier | TokenKind::KwExport
        ),
        Route::Import => {
            property_word(next.kind)
                || matches!(
                    next.kind,
                    TokenKind::StringLiteral | TokenKind::Star | TokenKind::LeftBrace
                )
        }
        Route::Variable => variable_statement::lead(src, mode, q.pos),
    }
}

fn walk(src: Input<'_, '_>, mode: Mode, mut q: Request, mut word: Token) -> bool {
    loop {
        if !NameRole::Property.accepts(word.kind) {
            return false;
        }
        let Ok(next) = scan(src, word.span.stop, Goal::Normal, mode) else {
            return false;
        };
        if !skip_prefix(word.kind, &next) {
            return terminal(src, mode, q, word.kind, &next);
        }
        q.pos = word.span.stop;
        word = next;
    }
}

pub(super) fn ahead(src: Input<'_, '_>, mode: Mode, q: Request) -> bool {
    let Ok(word) = scan(src, q.pos, Goal::Normal, mode) else {
        return false;
    };
    if word.kind == TokenKind::At {
        return true;
    }
    walk(src, mode, q, word)
}

fn modifier(k: TokenKind) -> bool {
    matches!(
        k,
        TokenKind::KwAccessor
            | TokenKind::KwPublic
            | TokenKind::KwPrivate
            | TokenKind::KwProtected
            | TokenKind::KwStatic
            | TokenKind::KwReadonly
    )
}

fn pair(src: Input<'_, '_>, mode: Mode, pos: usize) -> bool {
    let Ok(word) = scan(src, pos, Goal::Normal, mode) else {
        return false;
    };
    if !modifier(word.kind) {
        return false;
    }
    match scan(src, word.span.stop, Goal::Normal, mode) {
        Ok(next) => !next.preceding_line_break() && property_word(next.kind),
        Err(_) => false,
    }
}

pub(super) fn item(src: Input<'_, '_>, mode: Mode, q: Request) -> Step {
    if pair(src, mode, q.pos) && !ahead(src, mode, q) {
        return failed(ParseError::Miss);
    }
    Step::Call(Rule::Node(NodeRule::Statement), q, Frame::Forward)
}

pub(super) fn declaration(src: Input<'_, '_>, mode: Mode, q: Request) -> Step {
    if ahead(src, mode, q) {
        Step::Call(
            Rule::Node(NodeRule::ExportedDeclaration),
            q,
            Frame::Statements(StatementFrame::AfterExport(q)),
        )
    } else {
        failed(ParseError::Miss)
    }
}

#[cfg(test)]
pub(super) fn ahead_plain(src: &[u8], mode: Mode, q: Request) -> bool {
    ahead(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        mode,
        q,
    )
}
