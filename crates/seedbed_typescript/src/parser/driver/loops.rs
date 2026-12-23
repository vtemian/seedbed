use super::branch::{Lead, advance};
use super::import_token::{self, Mode};
use super::{
    Frame, Reply, StatementFrame, Step, cursor, failed, missing_expression, pending, publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Context, Kind, Node, NodeId, Parser, Request};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::terminator::{Terminator, parse_do_while_terminator};
use crate::text::Span;
use crate::token::TokenKind;

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Body(Option<NodeId>),
    Test(Option<NodeId>),
}

fn body(lead: Lead, test: Option<NodeId>) -> Step {
    Step::Call(
        Rule::Node(NodeRule::Statement),
        lead.q,
        Frame::Statements(StatementFrame::Loop(lead, Phase::Body(test))),
    )
}

fn test(lead: Lead, body: Option<NodeId>) -> Step {
    let context = Context {
        allow_in: true,
        ..lead.q.context
    };
    Step::Call(
        Rule::Node(NodeRule::Expression),
        Request { context, ..lead.q },
        Frame::Statements(StatementFrame::Loop(lead, Phase::Test(body))),
    )
}

fn opening(src: &[u8], state: &mut Parser, lead: Lead, statement: Option<NodeId>) -> Step {
    match import_token::take(src, state, lead.q.pos, TokenKind::LeftParen, Mode::Required) {
        Ok(span) => test(advance(lead, span.stop), statement),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: &[u8], state: &mut Parser, q: Request, post: bool) -> Step {
    let saved = state.log.checkpoint();
    let kind = if post {
        TokenKind::KwDo
    } else {
        TokenKind::KwWhile
    };
    let kw = match import_token::take(src, state, q.pos, kind, Mode::Word(q.context)) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q: Request { pos: kw.stop, ..q },
        start: kw.start,
        saved,
    };
    if post {
        body(lead, None)
    } else {
        opening(src, state, lead, None)
    }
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

fn terminate(src: &[u8], state: &mut Parser, lead: Lead, statement: NodeId, test: NodeId) -> Step {
    let stop = match parse_do_while_terminator(src, state, lead.q) {
        Ok(Terminator::Written(span)) => span.stop,
        Ok(Terminator::Inserted(p, _)) => p,
        Err(e) => return failed(e),
    };
    emit(
        state,
        advance(lead, stop),
        Kind::DoStatement(statement, test),
    )
}

fn close(
    src: &[u8],
    state: &mut Parser,
    lead: Lead,
    statement: Option<NodeId>,
    test: NodeId,
) -> Step {
    let item = match import_token::take(
        src,
        state,
        lead.q.pos,
        TokenKind::RightParen,
        Mode::Required,
    ) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = advance(lead, item.stop);
    match statement {
        Some(id) => terminate(src, state, lead, id, test),
        None => body(lead, Some(test)),
    }
}

fn keyword(src: &[u8], state: &mut Parser, lead: Lead, statement: NodeId) -> Step {
    let mode = Mode::RequiredWord(lead.q.context);
    match import_token::take(src, state, lead.q.pos, TokenKind::KwWhile, mode) {
        Ok(span) => opening(src, state, advance(lead, span.stop), Some(statement)),
        Err(e) => failed(e),
    }
}

pub(super) fn resume(
    src: &[u8],
    state: &mut Parser,
    lead: Lead,
    phase: Phase,
    reply: Reply,
) -> Step {
    let value = match reply {
        Ok(value) => value,
        Err(StageError::Parse(ParseError::Miss)) => {
            return missing_expression(src, state, lead.q.pos);
        }
        Err(StageError::Pending(target)) => return pending(state, lead.saved, target),
        other => return Step::Done(other),
    };
    let Some(item) = cursor::unpack(&value) else {
        return Step::Done(Ok(value));
    };
    let lead = advance(lead, item.stop);
    match phase {
        Phase::Body(None) => keyword(src, state, lead, item.node.id),
        Phase::Body(Some(test)) => emit(state, lead, Kind::WhileStatement(test, item.node.id)),
        Phase::Test(statement) => close(src, state, lead, statement, item.node.id),
    }
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    fn request() -> Request {
        Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn while_and_do_terminate_at_their_own_boundaries() {
        for mode in [Mode::Ts, Mode::Tsx] {
            for (src, stop, tokens, post) in [
                (" while (x) ; next", 12, 5, false),
                ("do ; while(x); next", 14, 7, true),
                ("do ; while(x) next", 13, 6, true),
                ("do ; while(x)\nnext", 13, 6, true),
            ] {
                let rule = Rule::Node(NodeRule::IterationStatement);
                let mut s = Parser::empty(mode);
                let Ok(Value::Node(loop_node)) =
                    probe_incremental(src.as_bytes(), &mut s, request(), rule)
                else {
                    panic!("expected iteration in {src}")
                };
                assert_eq!(loop_node.span.stop, stop);
                assert_eq!(s.log.checkpoint(), tokens);
                match s.node(loop_node.id).unwrap().kind {
                    Kind::DoStatement(body, test) if post => {
                        assert!(
                            s.node(body).unwrap().span.stop <= s.node(test).unwrap().span.start
                        );
                    }
                    Kind::WhileStatement(test, body) if !post => {
                        assert!(
                            s.node(test).unwrap().span.stop <= s.node(body).unwrap().span.start
                        );
                    }
                    _ => panic!("unexpected iteration in {src}"),
                }
            }
        }
    }

    #[test]
    fn iteration_enters_while_before_scanning() {
        let rule = Rule::Node(NodeRule::IterationStatement);
        let mut state = Parser::empty(Mode::Tsx);
        let mut q = Request {
            pos: 0,
            depth: 1,
            context: Context::root(),
        };
        assert!(matches!(
            probe_incremental(b"/*", &mut state, q, rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        q.depth = 2;
        assert!(matches!(
            probe_incremental(b"/*", &mut state, q, rule),
            Err(StageError::Parse(ParseError::Lexical(_)))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }
}
