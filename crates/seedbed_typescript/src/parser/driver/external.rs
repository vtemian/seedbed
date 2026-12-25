use super::import_token::{Mode, take};
use super::module_statement::Lead;
use super::{
    Frame, ModuleFrame, Reply, Step, cursor, failed, missing_expression, pending, publish,
};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Kind, Node, Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::parser::type_word::invalid_escape;
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    pos: usize,
    reply: Reply,
) -> Step {
    let value = match reply {
        Ok(value) => value,
        Err(StageError::Parse(ParseError::Miss)) => return missing_expression(src, state, pos),
        Err(StageError::Pending(target)) => return pending(state, lead.saved, target),
        other => return Step::Done(other),
    };
    let Some(item) = cursor::unpack(&value) else {
        return Step::Done(Ok(value));
    };
    let right = match take(src, state, item.stop, TokenKind::RightParen, Mode::Required) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    publish(
        state,
        Node {
            span: Span {
                start: lead.start,
                stop: right.stop,
            },
            context: lead.q.context,
            kind: Kind::ExternalModuleReference(item.node.id),
        },
    )
}

fn begin(state: &mut Parser, q: Request, keyword: Token, left: Token) -> Step {
    if invalid_escape(q.context, keyword.flags) {
        return failed(ParseError::SyntaxError {
            offset: keyword.span.start,
        });
    }
    let lead = Lead {
        q,
        start: keyword.span.start,
        saved: state.log.checkpoint(),
    };
    let pos = left.span.stop;
    if let Err(e) = state.log.push(keyword) {
        return failed(e);
    }
    if let Err(e) = state.log.push(left) {
        return failed(e);
    }
    Step::Call(
        Rule::Node(NodeRule::ModuleSpecifier),
        Request { pos, ..q },
        Frame::Modules(ModuleFrame::External(lead, pos)),
    )
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let Ok(keyword) = scan(src, q.pos, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if keyword.kind != TokenKind::KwRequire {
        return failed(ParseError::Miss);
    }
    let Ok(left) = scan(src, keyword.span.stop, Goal::Normal, state.mode) else {
        return failed(ParseError::Miss);
    };
    if left.kind != TokenKind::LeftParen {
        return failed(ParseError::Miss);
    }
    begin(state, q, keyword, left)
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    #[test]
    fn require_lookahead_and_full_module_specifier() {
        let q = Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        };
        let rule = Rule::Node(NodeRule::ExternalModuleReference);
        let mut state = Parser::empty(Mode::Tsx);
        for src in ["'", "require", "require '", "require.x", "fun()"] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, q, rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
        for src in [" require ('pkg')", "require(name + part)", "require(a,b)"] {
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut state, q, rule) else {
                panic!("module reference")
            };
            assert_eq!(n.span.stop, src.len());
            assert!(matches!(
                state.node(n.id).unwrap().kind,
                Kind::ExternalModuleReference(_)
            ));
        }
        assert!(matches!(
            probe_incremental(b"require()", &mut state, q, rule),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
        ));
    }
}
