use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field};

use crate::diagnostic::Diagnostics;
use crate::message::Message;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const MAX_SCORE: usize = 15;

pub(crate) const COGNITIVE_COMPLEXITY: Rule = Rule {
    name: "cognitive-complexity",
    summary: "a function whose cognitive complexity is above 15",
    advice: "flatten it: return early instead of nesting, and move each branch that does real work into a named function",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy)]
enum Shape {
    If,
    Loop,
    Handler,
    Match,
    Case,
    Conditional,
    Operator,
    Scope,
    Plain,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let outermost = file
        .ast
        .functions()
        .filter(|function| file.ast.enclosing_function(*function).is_none());
    for function in outermost {
        let score = score(file.ast, function);
        if score > MAX_SCORE {
            let name = file.ast.function_name(function).unwrap_or_default();
            let message = Message::from(format!("{name} has a cognitive complexity of "))
                .above_maximum(score)
                .text(&format!(" (at most {MAX_SCORE})"));
            let subject = file.ast.dotted_name(function).unwrap_or_default();
            found.push_named(file, function, &subject, message);
        }
    }
}

pub(crate) fn score(ast: &Ast, function: NodeId) -> usize {
    structure_score(ast, function) + recursive_calls(ast, function)
}

fn structure_score(ast: &Ast, function: NodeId) -> usize {
    let mut score = 0;
    let mut waiting: Vec<(NodeId, usize)> = ast
        .children(function)
        .filter(|child| ast.field(*child) == Some(Field::Body))
        .map(|child| (child, 0))
        .collect();
    while let Some((node, depth)) = waiting.pop() {
        let shape = shape(ast.kind(node));
        score += points(ast, node, shape, depth);
        for child in ast.children(node) {
            if let Some(level) = child_depth(ast, shape, child, depth) {
                waiting.push((child, level));
            }
        }
    }
    score
}

fn shape(kind: &NodeKind) -> Shape {
    if let NodeKind::Stmt(statement) = kind {
        return statement_shape(statement);
    }
    match kind {
        NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { .. }) => Shape::Handler,
        NodeKind::MatchCase(_) => Shape::Case,
        NodeKind::Expr(Expr::IfExp { .. }) => Shape::Conditional,
        NodeKind::Expr(Expr::BoolOp { .. }) => Shape::Operator,
        NodeKind::Expr(Expr::Lambda { .. }) => Shape::Scope,
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => Shape::Plain,
    }
}

fn statement_shape(statement: &Stmt) -> Shape {
    match statement {
        Stmt::If { .. } => Shape::If,
        Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. } => Shape::Loop,
        Stmt::Match { .. } => Shape::Match,
        Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. } | Stmt::ClassDef { .. } => {
            Shape::Scope
        }
        Stmt::Return { .. }
        | Stmt::Delete { .. }
        | Stmt::Assign { .. }
        | Stmt::TypeAlias { .. }
        | Stmt::AugAssign { .. }
        | Stmt::AnnAssign { .. }
        | Stmt::With { .. }
        | Stmt::AsyncWith { .. }
        | Stmt::Raise { .. }
        | Stmt::Try { .. }
        | Stmt::TryStar { .. }
        | Stmt::Assert { .. }
        | Stmt::Import { .. }
        | Stmt::ImportFrom { .. }
        | Stmt::Global { .. }
        | Stmt::Nonlocal { .. }
        | Stmt::Expr { .. }
        | Stmt::Pass
        | Stmt::Break
        | Stmt::Continue => Shape::Plain,
    }
}

fn points(ast: &Ast, node: NodeId, shape: Shape, depth: usize) -> usize {
    match shape {
        Shape::If if is_elif(ast, node) => has_orelse(ast, node),
        Shape::If | Shape::Loop => 1 + depth + has_orelse(ast, node),
        Shape::Handler | Shape::Match | Shape::Conditional => 1 + depth,
        Shape::Operator => 1,
        Shape::Case | Shape::Scope | Shape::Plain => 0,
    }
}

fn has_orelse(ast: &Ast, node: NodeId) -> usize {
    usize::from(
        ast.children(node)
            .any(|child| ast.field(child) == Some(Field::Orelse)),
    )
}

pub(crate) fn is_elif(ast: &Ast, node: NodeId) -> bool {
    ast.parent(node)
        .is_some_and(|parent| ast.is_sole_orelse_if(parent, node))
        && ast.text(ast.range(node)).starts_with("elif")
}

fn child_depth(ast: &Ast, shape: Shape, child: NodeId, depth: usize) -> Option<usize> {
    let field = ast.field(child);
    match shape {
        Shape::If if field == Some(Field::Test) || is_elif(ast, child) => Some(depth),
        Shape::If | Shape::Conditional | Shape::Scope => Some(depth + 1),
        Shape::Loop if field == Some(Field::Target) => None,
        Shape::Loop if matches!(field, Some(Field::Body | Field::Orelse)) => Some(depth + 1),
        Shape::Handler => (field == Some(Field::Body)).then_some(depth + 1),
        Shape::Match => (field == Some(Field::Cases)).then_some(depth + 1),
        Shape::Case => (field == Some(Field::Body)).then_some(depth),
        Shape::Loop | Shape::Operator | Shape::Plain => Some(depth),
    }
}

fn recursive_calls(ast: &Ast, function: NodeId) -> usize {
    let name = ast.function_name(function).unwrap_or_default();
    let mut calls = 0;
    let mut waiting = vec![function];
    while let Some(node) = waiting.pop() {
        calls += usize::from(calls_name(ast, node, &name));
        waiting.extend(ast.children(node));
    }
    calls
}

fn calls_name(ast: &Ast, node: NodeId, name: &str) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
        return false;
    };
    match ast.kind(*func) {
        NodeKind::Expr(Expr::Name { id, .. }) => ast.identifier(*id) == name,
        NodeKind::Expr(Expr::Attribute { value, attr, .. }) => {
            ast.identifier(*attr) == name && is_self(ast, *value)
        }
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
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => false,
    }
}

fn is_self(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "self")
}
