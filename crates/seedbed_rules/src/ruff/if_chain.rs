use seedbed_python::{NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::Ast;

#[derive(Clone, Copy)]
pub(super) struct Branch<'ast> {
    pub(super) node: NodeId,
    pub(super) test: NodeId,
    pub(super) body: &'ast [NodeId],
}

pub(super) struct Chain<'ast> {
    pub(super) branches: Vec<Branch<'ast>>,
    pub(super) otherwise: &'ast [NodeId],
}

pub(super) fn is_elif(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Stmt(Stmt::If { .. }))
        && ast.text(ast.range(node)).starts_with("elif")
}

pub(super) fn statement_parent(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let mut parent = ast.enclosing_statement(ast.parent(node)?)?;
    while is_elif(ast, parent) {
        parent = ast.enclosing_statement(ast.parent(parent)?)?;
    }
    Some(parent)
}

pub(super) fn read(ast: &Ast, node: NodeId) -> Option<Chain<'_>> {
    let mut chain = Chain {
        branches: Vec::new(),
        otherwise: &[],
    };
    let (mut node, mut test, mut body, mut orelse) = parts(ast, node)?;
    loop {
        chain.branches.push(Branch {
            node,
            test,
            body: ast.list(body),
        });
        let rest = ast.list(orelse);
        match rest {
            [next] if is_elif(ast, *next) => (node, test, body, orelse) = parts(ast, *next)?,
            _ => {
                chain.otherwise = rest;
                return Some(chain);
            }
        }
    }
}

fn parts(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId, NodeList, NodeList)> {
    let NodeKind::Stmt(Stmt::If { test, body, orelse }) = ast.kind(node) else {
        return None;
    };
    Some((node, *test, *body, *orelse))
}
