use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};

pub(super) struct Headers {
    ranges: Vec<(TextRange, NodeId)>,
}

impl Headers {
    pub(super) fn of(ast: &Ast) -> Self {
        let kinds = [
            NodeType::ClassDef,
            NodeType::FunctionDef,
            NodeType::AsyncFunctionDef,
            NodeType::Arg,
        ];
        let mut ranges = Vec::new();
        for node in ast.of_kinds(&kinds) {
            match ast.kind(node) {
                NodeKind::Stmt(Stmt::ClassDef {
                    bases, keywords, ..
                }) => {
                    ranges.extend(span(ast, *bases).map(|range| (range, node)));
                    ranges.extend(span(ast, *keywords).map(|range| (range, node)));
                }
                NodeKind::Stmt(
                    Stmt::FunctionDef {
                        returns: Some(returns),
                        ..
                    }
                    | Stmt::AsyncFunctionDef {
                        returns: Some(returns),
                        ..
                    },
                ) => ranges.push((ast.range(*returns), node)),
                NodeKind::Arg(arg) => {
                    let owner = ast.parent(node).and_then(|arguments| ast.parent(arguments));
                    let annotation = arg.annotation.map(|found| ast.range(found));
                    ranges.extend(annotation.zip(owner));
                }
                NodeKind::Mod(_)
                | NodeKind::Stmt(_)
                | NodeKind::Expr(_)
                | NodeKind::Comprehension(_)
                | NodeKind::ExceptHandler(_)
                | NodeKind::Arguments(_)
                | NodeKind::Keyword(_)
                | NodeKind::Alias(_)
                | NodeKind::WithItem(_)
                | NodeKind::MatchCase(_)
                | NodeKind::Pattern(_)
                | NodeKind::TypeIgnore(_)
                | NodeKind::TypeParam(_) => {}
            }
        }
        ranges.sort_unstable_by_key(|(range, _)| range.start);
        Self { ranges }
    }

    pub(super) fn holding(&self, range: TextRange) -> Option<NodeId> {
        let after = self
            .ranges
            .partition_point(|(header, _)| header.start <= range.start);
        let (header, owner) = self.ranges.get(after.checked_sub(1)?)?;
        (range.end <= header.end).then_some(*owner)
    }
}

fn span(ast: &Ast, list: NodeList) -> Option<TextRange> {
    let nodes = ast.list(list);
    let (first, end) = nodes.first().zip(nodes.last())?;
    Some(TextRange {
        start: ast.range(*first).start,
        end: ast.range(*end).end,
    })
}

pub(super) fn contains(ast: &Ast, list: NodeList, child: NodeId) -> bool {
    let child = ast.range(child);
    span(ast, list).is_some_and(|span| span.start <= child.start && child.end <= span.end)
}

pub(super) fn is_conditional(ast: &Ast, node: NodeId) -> bool {
    let mut child = node;
    let mut is_apart = false;
    while let Some(parent) = ast.parent(child) {
        match ast.kind(parent) {
            NodeKind::Stmt(Stmt::If { .. } | Stmt::While { .. } | Stmt::Match { .. }) => {
                return true;
            }
            NodeKind::Stmt(Stmt::Expr { value }) => {
                if matches!(ast.kind(*value), NodeKind::Expr(Expr::IfExp { .. })) {
                    return true;
                }
            }
            NodeKind::Stmt(
                Stmt::For { orelse, .. }
                | Stmt::AsyncFor { orelse, .. }
                | Stmt::Try { orelse, .. }
                | Stmt::TryStar { orelse, .. },
            ) => {
                if contains(ast, *orelse, child) {
                    return true;
                }
            }
            NodeKind::ExceptHandler(_) => {
                if !is_apart {
                    return true;
                }
            }
            NodeKind::Stmt(
                Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. },
            ) => is_apart = true,
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => {}
        }
        child = parent;
    }
    false
}
