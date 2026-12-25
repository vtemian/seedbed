use super::groups::{self, Target};
use super::groups_static::{self, Query};
use super::parameter::{Front, start_byte};
use super::{Frame, Reply, StatementFrame, Step, class_definition, failed, pending, publish};
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value};
use crate::parser::full::{Context, Items, Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Part {
    Function,
    Class,
    Alias,
    Interface,
    Enum,
    Module,
    Equals,
    Import,
    Default,
    Assignment,
    NamespaceExport,
    Export,
    Variable,
}

#[derive(Clone, Copy)]
struct Style {
    exported: Option<bool>,
    is_async: bool,
    ambient: bool,
}

pub(super) struct Head {
    q: Request,
    front: Front,
    style: Style,
}

fn next(part: Part) -> Option<Part> {
    match part {
        Part::Function | Part::Class => Some(Part::Alias),
        Part::Alias => Some(Part::Interface),
        Part::Interface => Some(Part::Enum),
        Part::Enum => Some(Part::Module),
        Part::Module => Some(Part::Equals),
        Part::Equals => Some(Part::Import),
        Part::Import => Some(Part::Default),
        Part::Default => Some(Part::Assignment),
        Part::Assignment => Some(Part::NamespaceExport),
        Part::NamespaceExport => Some(Part::Export),
        Part::Export => Some(Part::Variable),
        Part::Variable => None,
    }
}

fn target(part: Part) -> NodeRule {
    match part {
        Part::Function => NodeRule::FunctionDeclaration,
        Part::Class => NodeRule::ClassDeclaration,
        Part::Alias => NodeRule::TypeAliasDeclaration,
        Part::Interface => NodeRule::InterfaceDeclaration,
        Part::Enum => NodeRule::EnumDeclaration,
        Part::Module => NodeRule::ModuleDeclaration,
        Part::Equals => NodeRule::ImportEqualsDeclaration,
        Part::Import => NodeRule::ImportDeclaration,
        Part::Default => NodeRule::ExportDefault,
        Part::Assignment => NodeRule::ExportAssignment,
        Part::NamespaceExport => NodeRule::NamespaceExportDeclaration,
        Part::Export => NodeRule::ExportDeclaration,
        Part::Variable => NodeRule::VariableStatement,
    }
}

fn scope(context: Context, style: Style, part: Part) -> Context {
    match part {
        Part::Function => Context {
            declaration_export: style.exported,
            async_modifier: style.is_async,
            ..context
        },
        Part::Class => Context {
            declaration_export: style.exported,
            async_modifier: false,
            ..context
        },
        Part::Alias
        | Part::Interface
        | Part::Enum
        | Part::Module
        | Part::Equals
        | Part::Import
        | Part::Default
        | Part::Assignment
        | Part::NamespaceExport
        | Part::Export
        | Part::Variable => context,
    }
}

fn attempt(head: Head, part: Part) -> Step {
    let child = Request {
        context: scope(head.q.context, head.style, part),
        ..head.q
    };
    Step::Call(
        Rule::Node(target(part)),
        child,
        Frame::Statements(StatementFrame::Declaration(head, part)),
    )
}

pub(super) fn grouped(state: &Parser, q: Request, exported: bool) -> Step {
    groups::begin(groups::Head {
        saved: state.log.checkpoint(),
        inner: q,
        target: Target::Declaration(exported),
    })
}

fn finish(state: &mut Parser, head: Head, reply: Reply) -> Step {
    let Some(items) = head.front.mods else {
        return match reply {
            Err(StageError::Parse(ParseError::Miss)) => grouped(state, head.q, false),
            other => Step::Done(other),
        };
    };
    match reply {
        Ok(Value::Node(n)) => publish(
            state,
            Node {
                span: Span {
                    start: head.front.first,
                    stop: n.span.stop,
                },
                context: head.q.context,
                kind: Kind::ModifiedDeclaration(items, n.id, head.style.ambient),
            },
        ),
        Err(StageError::Parse(ParseError::Miss)) => {
            failed(ParseError::SyntaxError { offset: head.q.pos })
        }
        Err(StageError::Pending(target)) => pending(state, head.front.saved, target),
        other => Step::Done(other),
    }
}

pub(super) fn resume(state: &mut Parser, head: Head, part: Part, reply: Reply) -> Step {
    if matches!(reply, Err(StageError::Parse(ParseError::Miss))) {
        return match next(part) {
            Some(more) => attempt(head, more),
            None => finish(state, head, reply),
        };
    }
    finish(state, head, reply)
}

fn first(kind: TokenKind) -> Part {
    if kind == TokenKind::KwFunction {
        Part::Function
    } else if kind == TokenKind::KwClass {
        Part::Class
    } else {
        Part::Alias
    }
}

fn worker(src: Input<'_, '_>, state: &mut Parser, head: Head) -> Step {
    match scan(src, head.q.pos, Goal::Normal, state.mode) {
        Ok(t) => attempt(head, first(t.kind)),
        Err(e) => finish(state, head, Err(StageError::Parse(ParseError::Lexical(e)))),
    }
}

fn style(state: &Parser, items: &Items) -> Style {
    Style {
        exported: class_definition::exported(state, items),
        is_async: groups_static::any(state, items, Query::Async),
        ambient: groups_static::any(state, items, Query::Declare),
    }
}

fn scoped(mut q: Request, pos: usize, style: Style) -> Request {
    q.pos = pos;
    if style.ambient {
        q.context.ambient = true;
    }
    q
}

fn matches_export(style: Style, exported: bool) -> bool {
    style.exported.is_some() == exported
}

pub(super) fn after_groups(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    (saved, exported): (usize, bool),
    mods: Option<Items>,
) -> Step {
    let Some(items) = mods else {
        return failed(ParseError::Miss);
    };
    let style = style(state, &items);
    if !matches_export(style, exported) {
        state.log.rewind(saved);
        return failed(ParseError::Miss);
    }
    let q = scoped(q, items.span.stop, style);
    let front = Front {
        saved,
        first: start_byte(state, &items),
        mods: Some(items),
    };
    worker(src, state, Head { q, front, style })
}

pub(super) fn after_export(
    src: Input<'_, '_>,
    state: &mut Parser,
    q: Request,
    reply: Reply,
) -> Step {
    if !matches!(reply, Err(StageError::Parse(ParseError::Miss))) {
        return Step::Done(reply);
    }
    let front = Front {
        saved: state.log.checkpoint(),
        mods: None,
        first: q.pos,
    };
    let style = Style {
        exported: None,
        is_async: false,
        ambient: false,
    };
    worker(src, state, Head { q, front, style })
}
