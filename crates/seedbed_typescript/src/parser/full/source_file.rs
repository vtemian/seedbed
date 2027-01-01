use super::file::FileKind;
use super::file_hints::{self, Batch, Hints};
use super::file_module::{self, Indicator, Table};
use super::file_operation::{self, Failure, Reparse};
use super::file_reparse::Selected;
use super::{Items, Node, NodeId, Parser};
use crate::text::Span;
use crate::token::Mode;
use crate::trace::Trace;

pub struct SourceFile {
    source_kind: FileKind,
    range: Span,
    list: Items,
    last: Span,
    hints: Hints,
    external: Option<NodeId>,
    module_kind: Indicator,
    decision: Option<Reparse>,
    again: bool,
    parser: Parser,
}

impl SourceFile {
    #[must_use]
    pub fn kind(&self) -> FileKind {
        self.source_kind
    }

    #[must_use]
    pub fn span(&self) -> Span {
        self.range
    }

    #[must_use]
    pub fn statements(&self) -> &Items {
        &self.list
    }

    #[must_use]
    pub fn eof(&self) -> Span {
        self.last
    }

    #[must_use]
    pub fn indicator(&self) -> Option<NodeId> {
        self.external
    }

    #[must_use]
    pub fn module(&self) -> Indicator {
        self.module_kind
    }

    #[must_use]
    pub fn reparse(&self) -> Option<Reparse> {
        self.decision
    }

    #[must_use]
    pub fn reparsed(&self) -> bool {
        self.again
    }

    #[must_use]
    pub fn possibly_contains_dynamic_import(&self) -> bool {
        self.hints.dynamic
    }

    #[must_use]
    pub fn possibly_contains_import_meta(&self) -> bool {
        self.hints.import_meta
    }

    #[must_use]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.parser.node(id)
    }

    #[must_use]
    pub fn trace(&self) -> &Trace {
        &self.parser.log
    }

    #[must_use]
    pub fn state(&self) -> &Parser {
        &self.parser
    }
}

pub(super) fn javascript_tree(range: Span, list: Items, eof: Span, state: Parser) -> SourceFile {
    let source_kind = match state.mode {
        Mode::Ts => FileKind::Ts,
        Mode::Tsx => FileKind::Tsx,
    };
    SourceFile {
        source_kind,
        range,
        list,
        last: eof,
        hints: file_hints::empty(),
        external: None,
        module_kind: Indicator::Script,
        decision: None,
        again: false,
        parser: state,
    }
}

fn finish(src: &[u8], table: &Table, selected: Selected, hints: Hints) -> SourceFile {
    let (module_kind, external) = file_module::from_table(table, &selected);
    let decision = file_operation::parse_reparse_module(&selected);
    let again = selected.reparsed();
    SourceFile {
        source_kind: selected.kind,
        range: Span {
            start: 0,
            stop: src.len(),
        },
        list: selected.statements,
        last: selected.eof,
        hints,
        external,
        module_kind,
        decision,
        again,
        parser: selected.state,
    }
}

fn publish(src: &[u8], selected: Selected, depth: usize) -> Result<SourceFile, Failure> {
    let table = file_module::scan(src, &selected.state);
    let batch = Batch {
        kind: selected.kind,
        log: selected.first_trace(),
        entries: &selected.first,
    };
    match file_hints::fold(src, batch, &table, depth) {
        Ok(hints) => Ok(finish(src, &table, selected, hints)),
        Err(error) => Err(Failure::Parse(error)),
    }
}

pub fn parse_source_file(src: &[u8], kind: FileKind, depth: usize) -> Result<SourceFile, Failure> {
    match file_operation::accepted(src, kind, depth) {
        Err(why) => Err(why),
        Ok(selected) => publish(src, selected, depth),
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/source_file_tests.rs"]
mod tests;
