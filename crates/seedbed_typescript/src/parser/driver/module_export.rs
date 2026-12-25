use super::import_token::{Mode, take};
use super::module_source::{self, Head, Owner};
use super::module_statement::{self, Lead};
use super::{Step, failed};
use crate::error::ParseError;
use crate::parser::clause::read_export_clause;
use crate::parser::full::{Parser, Request};
use crate::parser::reader::{Input, scan};
use crate::token::{Goal, Token, TokenKind};

fn followed_by_as(src: Input<'_, '_>, mode: crate::Mode, pos: usize) -> bool {
    match scan(src, pos, Goal::Normal, mode) {
        Ok(next) => next.kind == TokenKind::KwAs,
        Err(_) => false,
    }
}

fn bare(src: Input<'_, '_>, state: &mut Parser, lead: Lead, typed: bool, star: Token) -> Step {
    let stop = star.span.stop;
    if followed_by_as(src, state.mode, stop) {
        return module_statement::rollback(state, lead.saved);
    }
    if let Err(e) = state.log.push(star) {
        return failed(e);
    }
    let head = Head {
        lead,
        owner: Owner::Export(typed, None),
    };
    module_source::from(src, state, head, stop, true)
}

fn names(
    src: Input<'_, '_>,
    state: &mut Parser,
    (lead, pos): (Lead, usize),
    (typed, star): (bool, bool),
    first: Token,
) -> Step {
    let q = Request {
        pos,
        context: module_statement::scope(lead.q.context, true),
        ..lead.q
    };
    let clause = match read_export_clause(src, state, q) {
        Ok(clause) => clause,
        Err(ParseError::Miss) => {
            if star {
                return bare(src, state, lead, typed, first);
            }
            return module_statement::rollback(state, lead.saved);
        }
        Err(e) => return failed(e),
    };
    let head = Head {
        lead,
        owner: Owner::Export(typed, Some(clause.id)),
    };
    module_source::from(src, state, head, clause.span.stop, star)
}

fn route(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize, typed: bool) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if item.kind == TokenKind::LeftBrace {
        return names(src, state, (lead, pos), (typed, false), item);
    }
    if item.kind == TokenKind::Star {
        return names(src, state, (lead, pos), (typed, true), item);
    }
    module_statement::rollback(state, lead.saved)
}

fn phase(src: Input<'_, '_>, state: &mut Parser, lead: Lead, pos: usize) -> Step {
    match take(
        src,
        state,
        pos,
        TokenKind::KwType,
        Mode::Word(lead.q.context),
    ) {
        Ok(t) => route(src, state, lead, t.stop, true),
        Err(ParseError::Miss) => route(src, state, lead, pos, false),
        Err(e) => failed(e),
    }
}

pub(super) fn start(src: Input<'_, '_>, state: &mut Parser, q: Request) -> Step {
    let saved = state.log.checkpoint();
    let kw = match take(
        src,
        state,
        q.pos,
        TokenKind::KwExport,
        Mode::Word(q.context),
    ) {
        Ok(kw) => kw,
        Err(e) => return failed(e),
    };
    let lead = Lead {
        q,
        saved,
        start: kw.start,
    };
    phase(src, state, lead, kw.stop)
}

#[cfg(test)]
mod tests {
    use super::super::probe_incremental;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{Mode, NodeRule, ParseError, Rule};

    #[test]
    fn reexports_preserve_empty_lists_and_require_from_after_a_star() {
        let q = Request {
            pos: 0,
            depth: 64,
            context: Context::root(),
        };
        let rule = Rule::Node(NodeRule::ExportDeclaration);
        let mut state = Parser::empty(Mode::Ts);
        for src in [
            "export default x",
            "export = x",
            "export type Name = string",
        ] {
            let result = probe_incremental(src.as_bytes(), &mut state, q, rule);
            assert!(matches!(result, Err(StageError::Parse(ParseError::Miss))));
            assert_eq!(state.log.checkpoint(), 0);
        }
        for (src, typed, clause, source, attrs) in [
            ("export {};", false, true, false, false),
            ("export type {A as B};", true, true, false, false),
            ("export * from 'pkg';", false, false, true, false),
            ("export type * as NS from 'pkg';", true, true, true, false),
            ("export * from 'pkg' assert {};", false, false, true, true),
            ("export {X} from 'pkg'\nwith {};", false, true, true, false),
        ] {
            let Ok(Value::Node(n)) = probe_incremental(src.as_bytes(), &mut state, q, rule) else {
                panic!("module export")
            };
            let Kind::ExportDeclaration(ty, names, spec, attributes) =
                state.node(n.id).unwrap().kind
            else {
                panic!("export fields")
            };
            assert_eq!(
                (ty, names.is_some(), spec.is_some(), attributes.is_some()),
                (typed, clause, source, attrs),
            );
            assert_eq!(n.span.stop, src.split("\nwith").next().unwrap().len());
        }
        let result = probe_incremental(b"export *;", &mut state, q, rule);
        assert!(matches!(
            result,
            Err(StageError::Parse(ParseError::SyntaxError { offset: 8 }))
        ));
    }
}
