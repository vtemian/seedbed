use super::import_token::{self, Mode};
use super::{
    Frame, Reply, StatementFrame, Step, cursor, failed, missing_expression, pending, publish,
    switch,
};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::scanner::scan;
use crate::text::Span;
use crate::token::{Goal, TokenKind};

#[derive(Clone, Copy)]
pub(super) enum Entry {
    Case,
    Default,
    Switch,
}

#[derive(Clone, Copy)]
pub(super) struct Lead {
    pub(super) saved: usize,
    pub(super) start: usize,
    pub(super) q: Request,
}

#[derive(Clone, Copy)]
pub(super) enum Phase {
    CaseTest,
    SwitchTest,
    SwitchBody(NodeId),
}

pub(super) enum Gate {
    Brace,
    End,
}

fn accepts(gate: Gate, kind: TokenKind) -> bool {
    match gate {
        Gate::Brace => kind == TokenKind::LeftBrace,
        Gate::End => matches!(
            kind,
            TokenKind::KwCase | TokenKind::KwDefault | TokenKind::RightBrace
        ),
    }
}

pub(super) fn check(src: &[u8], state: &Parser, pos: usize, gate: Gate) -> Result<(), ParseError> {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(t) => t,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if accepts(gate, item.kind) {
        Ok(())
    } else {
        Err(ParseError::SyntaxError {
            offset: item.span.start,
        })
    }
}

pub(super) fn advance(lead: Lead, pos: usize) -> Lead {
    Lead {
        q: Request { pos, ..lead.q },
        ..lead
    }
}

pub(super) fn ask(lead: Lead, target: NodeRule, phase: Phase) -> Step {
    let mut child = lead.q;
    if matches!(phase, Phase::CaseTest | Phase::SwitchTest) {
        child.context.allow_in = true;
    }
    Step::Call(
        Rule::Node(target),
        child,
        Frame::Statements(StatementFrame::Control(lead, phase)),
    )
}

pub(super) fn emit(state: &mut Parser, lead: Lead, kind: Kind) -> Step {
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop: lead.q.pos,
            },
            context: lead.q.context,
            kind,
        },
    )
}

fn keyword(entry: Entry) -> TokenKind {
    match entry {
        Entry::Case => TokenKind::KwCase,
        Entry::Default => TokenKind::KwDefault,
        Entry::Switch => TokenKind::KwSwitch,
    }
}

fn begin(src: &[u8], state: &mut Parser, lead: Lead, entry: Entry) -> Step {
    match entry {
        Entry::Case => ask(lead, NodeRule::Expression, Phase::CaseTest),
        Entry::Default => switch::colon(src, state, lead, None),
        Entry::Switch => switch::opening(src, state, lead),
    }
}

pub(super) fn start(src: &[u8], state: &mut Parser, q: Request, entry: Entry) -> Step {
    let saved = state.log.checkpoint();
    let kw = match import_token::take(src, state, q.pos, keyword(entry), Mode::Word(q.context)) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        saved,
        start: kw.start,
        q: Request { pos: kw.stop, ..q },
    };
    begin(src, state, lead, entry)
}

pub(super) fn decline(state: &mut Parser, saved: usize) -> Step {
    state.log.rewind(saved);
    failed(ParseError::Miss)
}

fn absent(src: &[u8], state: &mut Parser, lead: Lead, phase: Phase) -> Step {
    match phase {
        Phase::CaseTest | Phase::SwitchTest => missing_expression(src, state, lead.q.pos),
        Phase::SwitchBody(_) => decline(state, lead.saved),
    }
}

fn accept(src: &[u8], state: &mut Parser, lead: Lead, phase: Phase, item: Parsed) -> Step {
    match phase {
        Phase::CaseTest => switch::colon(src, state, lead, Some(item.id)),
        Phase::SwitchTest => switch::close(src, state, lead, item.id),
        Phase::SwitchBody(test) => emit(state, lead, Kind::SwitchStatement(test, item.id)),
    }
}

pub(super) fn resume(
    src: &[u8],
    state: &mut Parser,
    lead: Lead,
    phase: Phase,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        Err(StageError::Parse(ParseError::Miss)) => absent(src, state, lead, phase),
        Err(e) => Step::Done(Err(e)),
        Ok(x) => match cursor::unpack(&x) {
            Some(item) => accept(src, state, advance(lead, item.stop), phase, item.node),
            None => Step::Done(Ok(x)),
        },
    }
}
