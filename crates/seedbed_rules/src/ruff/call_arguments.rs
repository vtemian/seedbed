use seedbed_python::{Expr, NodeId, NodeKind, TextRange};
use seedbed_python_ast::Ast;

#[derive(Clone, Copy)]
pub struct Call<'ast> {
    ast: &'ast Ast,
    pub func: NodeId,
    pub args: &'ast [NodeId],
    pub keywords: &'ast [NodeId],
}

impl Call<'_> {
    #[must_use]
    pub fn keyword(self, name: &str) -> Option<(NodeId, NodeId)> {
        self.keywords.iter().find_map(|node| {
            let (arg, value) = keyword_parts(self.ast, *node)?;
            let is_named = self.ast.identifier(arg?) == name;
            is_named.then_some((*node, value))
        })
    }

    #[must_use]
    pub fn positional(self, index: usize) -> Option<NodeId> {
        let plain = self.args.iter().take_while(|node| {
            !matches!(self.ast.kind(**node), NodeKind::Expr(Expr::Starred { .. }))
        });
        plain.copied().nth(index)
    }

    #[must_use]
    pub fn has_starred(self) -> bool {
        self.args.iter().any(|node| self.is_starred(*node))
    }

    #[must_use]
    pub fn all_starred(self) -> bool {
        self.args.iter().all(|node| self.is_starred(*node))
    }

    #[must_use]
    pub fn has_double_starred(self) -> bool {
        self.keywords
            .iter()
            .any(|node| keyword_parts(self.ast, *node).is_some_and(|(arg, _)| arg.is_none()))
    }

    fn is_starred(self, node: NodeId) -> bool {
        matches!(self.ast.kind(node), NodeKind::Expr(Expr::Starred { .. }))
    }

    #[must_use]
    pub fn argument(self, name: &str, position: usize) -> Option<NodeId> {
        let named = self.keyword(name).map(|(_, value)| value);
        named.or_else(|| self.positional(position))
    }
}

#[must_use]
pub fn call(ast: &Ast, node: NodeId) -> Option<Call<'_>> {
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
