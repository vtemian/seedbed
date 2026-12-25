use super::module_statement::{self, Lead};
use super::{Frame, ModuleFrame, Reply, Step, cursor, failed, pending, static_import};
use crate::error::ParseError;
use crate::parser::clause::read_import_phase;
use crate::parser::dispatch::StageError;
use crate::parser::full::{ImportPhase, Kind, NodeId, Parser, Request};
use crate::parser::primary::read_identifier_reference;
use crate::parser::reader::{Input, scan};
use crate::parser::rule::{NodeRule, Rule};
use crate::token::{Goal, Token, TokenKind};

#[derive(Clone, Copy)]
pub(super) struct Target {
    pub(super) lead: Lead,
    pub(super) key: NodeId,
    pub(super) typed: bool,
}

pub(super) fn resume(src: Input<'_, '_>, state: &mut Parser, target: Target, reply: Reply) -> Step {
    let lead = target.lead;
    match reply {
        Ok(value) => {
            let Some(item) = cursor::unpack(&value) else {
                return Step::Done(Ok(value));
            };
            let kind = Kind::ImportEqualsDeclaration(target.key, target.typed, item.node.id);
            module_statement::finish(src, state, (lead, false), kind, item.stop)
        }
        Err(StageError::Parse(ParseError::Miss)) => module_statement::rollback(state, lead.saved),
        Err(StageError::Pending(target)) => pending(state, lead.saved, target),
        other => Step::Done(other),
    }
}

fn separator(src: Input<'_, '_>, state: &mut Parser, pos: usize) -> Result<usize, ParseError> {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return Err(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::KwFrom || item.kind == TokenKind::Comma {
        return Err(ParseError::Miss);
    }
    if item.kind != TokenKind::Equal {
        return Err(ParseError::SyntaxError {
            offset: item.span.start,
        });
    }
    let stop = item.span.stop;
    state.log.push(item)?;
    Ok(stop)
}

fn binding(src: Input<'_, '_>, state: &mut Parser, lead: Lead, typed: bool, pos: usize) -> Step {
    let q = Request { pos, ..lead.q };
    let key = match read_identifier_reference(src, state, q) {
        Ok(key) => key,
        Err(ParseError::Miss) => return module_statement::rollback(state, lead.saved),
        Err(e) => return failed(e),
    };
    let pos = match separator(src, state, key.span.stop) {
        Ok(stop) => stop,
        Err(ParseError::Miss) => return module_statement::rollback(state, lead.saved),
        Err(e) => return failed(e),
    };
    let target = Target {
        lead,
        key: key.id,
        typed,
    };
    Step::Call(
        Rule::Node(NodeRule::ModuleReference),
        Request { pos, ..lead.q },
        Frame::Modules(ModuleFrame::ImportEquals(target)),
    )
}

fn branch(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize, first: Token) -> Step {
    match read_import_phase(src, state.mode, lead.q.context, &first) {
        ImportPhase::Ordinary => binding(src, state, lead, false, pos),
        ImportPhase::TypeOnly => {
            let stop = first.span.stop;
            if let Err(e) = state.log.push(first) {
                return failed(e);
            }
            binding(src, state, lead, true, stop)
        }
        ImportPhase::Deferred => module_statement::rollback(state, lead.saved),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let (kw, first) = match static_import::read(src, state, q) {
        Ok(pair) => pair,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q,
        saved,
        start: kw.start,
    };
    branch(src, state, lead, kw.stop, first)
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    #[test]
    fn import_equals_declines_default_imports_and_loads_external_or_dotted_targets() {
        let q = Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        };
        let rule = Rule::Node(NodeRule::ImportEqualsDeclaration);
        let mut state = Parser::empty(Mode::Ts);
        for src in [
            "import('pkg')",
            "import.meta",
            "import X from 'pkg'",
            "import X, {Y} from 'pkg'",
            "import type {X} from 'pkg'",
            "import defer * as M from 'pkg'",
            "import 'pkg'",
        ] {
            assert!(matches!(
                probe_incremental(src.as_bytes(), &mut state, q, rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
        for (src, typed) in [
            ("import type = A.B;", false),
            ("import type from = require('pkg');", true),
            ("import defer = A.B.C", false),
        ] {
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut state, q, rule) else {
                panic!("import-equals declaration")
            };
            let Kind::ImportEqualsDeclaration(_, marker, _) = state.node(n.id).unwrap().kind else {
                panic!("import-equals fields")
            };
            assert_eq!(marker, typed);
            assert_eq!(n.span.stop, src.len());
        }
        assert!(matches!(
            probe_incremental(b"import X !", &mut state, q, rule),
            Err(StageError::Parse(ParseError::SyntaxError { offset: 9 }))
        ));
    }
}
