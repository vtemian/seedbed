use seedbed_python::{NodeId, NodeKind, NodeList, Stmt, TextRange};
use seedbed_python_ast::Ast;

#[derive(PartialEq, Eq)]
enum Arm {
    Body(u32),
    Else(u32),
    Finally(u32),
    Handler(u32),
}

pub(super) fn same_branch(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    innermost(ast, left) == innermost(ast, right)
}

fn innermost(ast: &Ast, node: NodeId) -> Option<Arm> {
    let is_handler = matches!(ast.kind(node), NodeKind::ExceptHandler(_));
    let mut child = if is_handler { ast.parent(node)? } else { node };
    while let Some(parent) = ast.parent(child) {
        if let Some(found) = arm(ast, parent, child) {
            return Some(found);
        }
        child = parent;
    }
    None
}

fn arm(ast: &Ast, parent: NodeId, child: NodeId) -> Option<Arm> {
    let range = ast.range(child);
    let holds = |list: &NodeList| holds(ast, *list, range);
    let body = |list: &NodeList| holds(list).then_some(Arm::Body(parent.0));
    let kind = ast.kind(parent);
    if let NodeKind::Stmt(Stmt::If { body, orelse, test }) = kind {
        return if holds(body) || test.0 == child.0 && is_elif(ast, parent) {
            Some(Arm::Body(parent.0))
        } else {
            holds(orelse).then_some(Arm::Else(parent.0))
        };
    }
    if let NodeKind::Stmt(
        Stmt::Try {
            body,
            orelse,
            finalbody,
            ..
        }
        | Stmt::TryStar {
            body,
            orelse,
            finalbody,
            ..
        },
    ) = kind
    {
        if matches!(ast.kind(child), NodeKind::ExceptHandler(_)) {
            return Some(Arm::Handler(child.0));
        }
        return if holds(body) || holds(orelse) {
            Some(Arm::Body(parent.0))
        } else {
            holds(finalbody).then_some(Arm::Finally(parent.0))
        };
    }
    match kind {
        NodeKind::Stmt(Stmt::With { body: list, .. } | Stmt::AsyncWith { body: list, .. }) => {
            body(list)
        }
        NodeKind::MatchCase(case) => body(&case.body),
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => None,
    }
}

fn holds(ast: &Ast, list: NodeList, child: TextRange) -> bool {
    let nodes = ast.list(list);
    let ends = nodes.first().zip(nodes.last());
    ends.is_some_and(|(first, last)| {
        ast.range(*first).start <= child.start && child.end <= ast.range(*last).end
    })
}

fn is_elif(ast: &Ast, node: NodeId) -> bool {
    ast.parent(node)
        .is_some_and(|parent| ast.is_sole_orelse_if(parent, node))
}
