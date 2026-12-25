use super::import_token::{Mode, take};
use super::module_statement::{self, Lead};
use super::{Frame, ModuleFrame, Reply, Step, cursor, failed, missing_expression, pending};
use crate::error::ParseError;
use crate::parser::dispatch::StageError;
use crate::parser::full::{Kind, Parser, Request};
use crate::parser::modifier::read_default_follows;
use crate::parser::reader::Input;
use crate::parser::rule::{NodeRule, Rule};
use crate::token::TokenKind;

pub(super) fn resume(
    src: Input<'_, '_>,
    state: &mut Parser,
    lead: Lead,
    (equals, pos): (bool, usize),
    reply: Reply,
) -> Step {
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            let kind = Kind::ExportAssignment(equals, item.node.id);
            module_statement::finish(src, state, (lead, true), kind, item.stop)
        }
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, pos),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn operand(lead: Lead, equals: bool, pos: usize) -> Step {
    let q = Request {
        context: module_statement::scope(lead.q.context, true),
        ..lead.q
    };
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        q.fresh_assignment(pos),
        Frame::Modules(ModuleFrame::ExportValue(lead, equals, pos)),
    )
}

fn marker(src: Input<'_, '_>, state: &mut Parser, lead: Lead, equals: bool, pos: usize) -> Step {
    let (kind, mode) = if equals {
        (TokenKind::Equal, Mode::Token)
    } else {
        (TokenKind::KwDefault, Mode::Word(lead.q.context))
    };
    let token = match take(src, state, pos, kind, mode) {
        Ok(token) => token,
        Err(ParseError::Miss) => return module_statement::rollback(state, lead.saved),
        Err(e) => return failed(e),
    };
    if !equals && read_default_follows(src, token.stop, state.mode) {
        return module_statement::rollback(state, lead.saved);
    }
    operand(lead, equals, token.stop)
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request, equals: bool) -> Step {
    let saved = state.log.checkpoint();
    let kw = match take(
        src,
        state,
        q.pos,
        TokenKind::KwExport,
        Mode::Word(q.context),
    ) {
        Ok(span) => span,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q,
        saved,
        start: kw.start,
    };
    marker(src, state, lead, equals, kw.stop)
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    fn request(pos: usize) -> Request {
        Request {
            pos,
            depth: 64,
            context: Context::root(),
        }
    }

    #[test]
    fn both_export_values_own_the_semicolon_and_enable_await_only_in_the_child() {
        for (src, rule, equals) in [
            (" export = await x;", NodeRule::ExportAssignment, true),
            (" export default await x;", NodeRule::ExportDefault, false),
        ] {
            let mut s = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(n)) =
                probe_incremental(src.as_bytes(), &mut s, request(0), Rule::Node(rule))
            else {
                panic!("export value")
            };
            assert_eq!((n.span.start, n.span.stop), (1, src.len()));
            let root = s.node(n.id).unwrap();
            assert!(!root.context.await_context);
            let Kind::ExportAssignment(eq, value) = root.kind else {
                panic!("assignment fields")
            };
            assert_eq!(eq, equals);
            let child = s.node(value).unwrap();
            assert!(child.context.await_context);
            assert!(matches!(child.kind, Kind::AwaitExpression(_)));
        }
    }

    #[test]
    fn default_declaration_lookahead_and_marker_misses_restore_all_words() {
        let mut s = Parser::empty(Mode::Ts);
        for src in [
            "x export = value;",
            "x export default function f(){}",
            "x export default async function f(){}",
            "x export default abstract class C{}",
            "x export default interface A{}",
            "x export default @dec class C{}",
        ] {
            let rule = Rule::Node(NodeRule::ExportDefault);
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut s, request(1), rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(s.log.checkpoint(), 0);
        }
        let rule = Rule::Node(NodeRule::ExportDefault);
        assert!(
            probe_incremental(
                b"export default async\nfunction f(){}",
                &mut s,
                request(0),
                rule
            )
            .is_ok()
        );
    }
}
