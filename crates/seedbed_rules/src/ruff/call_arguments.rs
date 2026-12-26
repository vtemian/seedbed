use seedbed_python::{Expr, NodeId, NodeKind, TextRange};
use seedbed_python_ast::Ast;

#[derive(Clone, Copy)]
pub(super) struct Call<'ast> {
    ast: &'ast Ast,
    pub(super) func: NodeId,
    pub(super) args: &'ast [NodeId],
    pub(super) keywords: &'ast [NodeId],
}

impl Call<'_> {
    pub(super) fn keyword(self, name: &str) -> Option<(NodeId, NodeId)> {
        self.keywords.iter().find_map(|node| {
            let (arg, value) = keyword_parts(self.ast, *node)?;
            let is_named = self.ast.identifier(arg?) == name;
            is_named.then_some((*node, value))
        })
    }

    pub(super) fn positional(self, index: usize) -> Option<NodeId> {
        let plain = self.args.iter().take_while(|node| {
            !matches!(self.ast.kind(**node), NodeKind::Expr(Expr::Starred { .. }))
        });
        plain.copied().nth(index)
    }

    pub(super) fn has_starred(self) -> bool {
        self.args.iter().any(|node| self.is_starred(*node))
    }

    pub(super) fn all_starred(self) -> bool {
        self.args.iter().all(|node| self.is_starred(*node))
    }

    pub(super) fn has_double_starred(self) -> bool {
        self.keywords
            .iter()
            .any(|node| keyword_parts(self.ast, *node).is_some_and(|(arg, _)| arg.is_none()))
    }

    fn is_starred(self, node: NodeId) -> bool {
        matches!(self.ast.kind(node), NodeKind::Expr(Expr::Starred { .. }))
    }

    pub(super) fn argument(self, name: &str, position: usize) -> Option<NodeId> {
        let named = self.keyword(name).map(|(_, value)| value);
        named.or_else(|| self.positional(position))
    }
}

pub(super) fn call(ast: &Ast, node: NodeId) -> Option<Call<'_>> {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(node)
    else {
        return None;
    };
    Some(Call {
        ast,
        func: *func,
        args: ast.list(*args),
        keywords: ast.list(*keywords),
    })
}

pub(super) fn keyword_parts(ast: &Ast, node: NodeId) -> Option<(Option<TextRange>, NodeId)> {
    let NodeKind::Keyword(keyword) = ast.kind(node) else {
        return None;
    };
    Some((keyword.arg, keyword.value))
}
