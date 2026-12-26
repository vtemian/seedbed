use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, BlockName, Constant};

pub(super) struct Facts<'ast> {
    pub(super) has_result: bool,
    pub(super) returns: Vec<NodeId>,
    pub(super) annotations: Vec<Cow<'ast, str>>,
    pub(super) non_locals: Vec<Cow<'ast, str>>,
}

#[derive(Default)]
pub(super) struct Surveys<'ast> {
    known: HashMap<u32, Option<Facts<'ast>>>,
}

impl<'ast> Surveys<'ast> {
    pub(super) fn of(&mut self, ast: &'ast Ast, function: NodeId) -> Option<&Facts<'ast>> {
        self.known
            .entry(function.0)
            .or_insert_with(|| survey(ast, function))
            .as_ref()
    }
}

pub(super) fn body_of(ast: &Ast, function: NodeId) -> &[NodeId] {
    let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
        ast.kind(function)
    else {
        return &[];
    };
    ast.list(*body)
}

fn survey(ast: &Ast, function: NodeId) -> Option<Facts<'_>> {
    let body = body_of(ast, function);
    if let [only] = body
        && matches!(ast.kind(*only), NodeKind::Stmt(Stmt::Return { .. }))
    {
        return None;
    }
    let mut facts = Facts {
        has_result: false,
        returns: Vec::new(),
        annotations: Vec::new(),
        non_locals: Vec::new(),
    };
    let mut waiting = body.to_vec();
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if matches!(
            kind,
            NodeKind::Expr(Expr::Yield { .. } | Expr::YieldFrom { .. })
        ) {
            return None;
        }
        if let NodeKind::Stmt(statement) = kind {
            visit(ast, (node, statement), &mut facts, &mut waiting);
        } else {
            waiting.extend(ast.children(node));
        }
    }
    Some(facts)
}

fn visit<'ast>(
    ast: &'ast Ast,
    (node, statement): (NodeId, &Stmt),
    facts: &mut Facts<'ast>,
    waiting: &mut Vec<NodeId>,
) {
    if let Stmt::FunctionDef {
        args,
        decorator_list,
        returns,
        ..
    }
    | Stmt::AsyncFunctionDef {
        args,
        decorator_list,
        returns,
        ..
    } = statement
    {
        waiting.extend_from_slice(ast.list(*decorator_list));
        waiting.extend(*returns);
        waiting.push(*args);
        return;
    }
    if let Stmt::ClassDef { decorator_list, .. } = statement {
        waiting.extend_from_slice(ast.list(*decorator_list));
        return;
    }
    record(ast, (node, statement), facts);
    waiting.extend(ast.children(node));
}

fn record<'ast>(ast: &'ast Ast, (node, statement): (NodeId, &Stmt), facts: &mut Facts<'ast>) {
    if let Stmt::Return { value } = statement {
        facts.returns.push(node);
        facts.has_result |= value.is_some_and(|value| !is_none(ast, value));
    } else if let Stmt::Global { names } | Stmt::Nonlocal { names } = statement {
        let start = usize::try_from(names.start).unwrap_or_default();
        let length = usize::try_from(names.len).unwrap_or_default();
        let ranges = ast.tree().identifiers.iter().skip(start).take(length);
        facts
            .non_locals
            .extend(ranges.map(|range| ast.identifier(*range)));
    } else if let Stmt::AnnAssign {
        target,
        value: None,
        ..
    } = statement
        && let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target)
    {
        facts.annotations.push(ast.identifier(*id));
    }
}

pub(super) fn is_none(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.constant(node), Some(Constant::None))
}

pub(super) fn is_function(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
    )
}

pub(super) fn parent_statement(ast: &Ast, node: NodeId) -> Option<NodeId> {
    ast.enclosing_statement(ast.parent(node)?)
}

pub(super) fn owner(ast: &Ast, statement: NodeId) -> Option<NodeId> {
    let mut parent = parent_statement(ast, statement);
    while let Some(node) = parent {
        if is_function(ast, node) {
            return Some(node);
        }
        if matches!(ast.kind(node), NodeKind::Stmt(Stmt::ClassDef { .. })) {
            return None;
        }
        parent = parent_statement(ast, node);
    }
    None
}

pub(super) struct Position<'ast> {
    pub(super) name: BlockName,
    pub(super) statements: &'ast [NodeId],
    pub(super) index: usize,
}

pub(super) fn position(ast: &Ast, statement: NodeId) -> Option<Position<'_>> {
    let owner = parent_statement(ast, statement).unwrap_or_else(|| ast.root());
    let start = ast.range(statement).start;
    ast.blocks(owner).into_iter().find_map(|block| {
        let statements = block.statements;
        let index = statements.partition_point(|other| ast.range(*other).start < start);
        let found = statements.get(index)?;
        (found.0 == statement.0).then_some(Position {
            name: block.name,
            statements,
            index,
        })
    })
}
