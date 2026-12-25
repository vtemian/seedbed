use super::module_source::{self, Head, Owner};
use super::module_statement::{self, Lead};
use super::{Step, failed, static_import};
use crate::error::ParseError;
use crate::name_role::NameRole;
use crate::parser::clause::{read_import_clause, read_import_phase};
use crate::parser::full::{Context, ImportPhase, Parser, Request};
use crate::parser::primary::permits_reference;
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Token, TokenKind};

fn allowed(context: Context, kind: TokenKind) -> bool {
    !(NameRole::Ordinary.accepts(kind) && permits_reference(context, kind))
        && kind != TokenKind::Star
        && kind != TokenKind::LeftBrace
}

fn bare(state: &mut Parser, lead: Lead, pos: usize, first: &Token) -> Step {
    if !allowed(lead.q.context, first.kind) {
        return module_statement::rollback(state, lead.saved);
    }
    module_source::operand(
        Head {
            lead,
            owner: Owner::Import(None),
        },
        pos,
    )
}

fn direct(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize, first: Token) -> Step {
    if !matches!(
        read_import_phase(src, state.mode, lead.q.context, &first),
        ImportPhase::Deferred
    ) {
        return bare(state, lead, pos, &first);
    }
    let stop = first.span.stop;
    if let Err(e) = state.log.push(first) {
        return failed(e);
    }
    let next = match scan(src, stop, Goal::Normal, state.mode) {
        Ok(next) => next,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    bare(state, lead, stop, &next)
}

fn branch(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize, first: Token) -> Step {
    let q = Request { pos, ..lead.q };
    let clause = match read_import_clause(src, state, q) {
        Ok(n) => n,
        Err(ParseError::Miss) => return direct(src, state, lead, pos, first),
        Err(e) => return failed(e),
    };
    let head = Head {
        lead,
        owner: Owner::Import(Some(clause.id)),
    };
    module_source::from(src, state, head, clause.span.stop, true)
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
    fn imports_keep_phase_attributes_and_line_sensitive_assertions() {
        let q = Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        };
        let rule = Rule::Node(NodeRule::ImportDeclaration);
        let mut state = Parser::empty(Mode::Tsx);
        for (src, clause, attrs) in [
            ("import 'pkg';", false, false),
            ("import defer 'pkg';", false, false),
            ("import type {X as Y} from 'pkg';", true, false),
            (
                "import defer * as ns from 'pkg' with { type: 'json' };",
                true,
                true,
            ),
            ("import 'pkg'\nwith {};", false, true),
            ("import X, {Y} from 'pkg' assert {};", true, true),
            ("import 'pkg'\nassert {};", false, false),
        ] {
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut state, q, rule) else {
                panic!("module import")
            };
            let Kind::ImportDeclaration(names, _, attributes) = state.node(n.id).unwrap().kind
            else {
                panic!("fields")
            };
            assert_eq!(names.is_some(), clause);
            assert_eq!(attributes.is_some(), attrs);
            assert_eq!(n.span.stop, src.split("\nassert").next().unwrap().len());
        }
        for src in ["import('x')", "import.meta", "import *"] {
            let mut s = Parser::empty(Mode::Ts);
            let result = probe_incremental(src.as_bytes(), &mut s, q, rule);
            if src == "import *" {
                assert!(matches!(
                    result,
                    Err(StageError::Parse(ParseError::SyntaxError { .. }))
                ));
            } else {
                assert!(matches!(result, Err(StageError::Parse(ParseError::Miss))));
                assert_eq!(s.log.checkpoint(), 0);
            }
        }
    }
}
