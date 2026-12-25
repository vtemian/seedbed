use seedbed_python::NodeId;

use crate::{Ast, NodeType};

pub struct Definitions {
    marks: Vec<(usize, Option<NodeId>)>,
}

struct Span {
    start: usize,
    end: usize,
    id: NodeId,
}

impl Definitions {
    pub(crate) fn new(ast: &Ast) -> Self {
        let mut spans: Vec<Span> = ast
            .of_kinds(&[
                NodeType::FunctionDef,
                NodeType::AsyncFunctionDef,
                NodeType::ClassDef,
            ])
            .map(|id| span(ast, id))
            .collect();
        spans.sort_unstable_by_key(|span| span.start);
        let mut definitions = Self { marks: Vec::new() };
        let mut open = Vec::new();
        for span in spans {
            definitions.close(&mut open, span.start);
            definitions.marks.push((span.start, Some(span.id)));
            open.push(span);
        }
        definitions.close(&mut open, usize::MAX);
        definitions
    }

    #[must_use]
    pub fn innermost(&self, offset: usize) -> Option<NodeId> {
        let after = self.marks.partition_point(|(at, _)| *at <= offset);
        self.marks.get(after.checked_sub(1)?)?.1
    }

    fn close(&mut self, open: &mut Vec<Span>, limit: usize) {
        while let Some(span) = open.pop_if(|span| span.end <= limit) {
            let outer = open.last().map(|outer| outer.id);
            self.marks.push((span.end, outer));
        }
    }
}

fn span(ast: &Ast, id: NodeId) -> Span {
    let end = ast.range(id).end;
    let rest = ast.source().as_bytes().get(end..).unwrap_or_default();
    let line = rest.iter().position(|byte| matches!(byte, b'\r' | b'\n'));
    Span {
        start: ast.statement_start(id),
        end: end + line.unwrap_or(rest.len()),
        id,
    }
}
