use std::collections::{HashSet, VecDeque};

use seedbed_python::{ExceptHandler, Expr, NodeId, NodeKind, Operator, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DUPLICATE_TRY_BLOCK_EXCEPTION: Rule = Rule {
    name: "duplicate-try-block-exception",
    summary: "an exception caught twice by one try statement",
    advice: "keep each exception in one handler",
    origin: Origin::Ruff("B025"),
    exempt_roles: &[],
    check: Check::File(check_duplicates),
};

pub(super) const EXCEPT_WITH_EMPTY_TUPLE: Rule = Rule {
    name: "except-with-empty-tuple",
    summary: "except with an empty tuple catches nothing",
    advice: "name the exceptions to handle",
    origin: Origin::Ruff("B029"),
    exempt_roles: &[],
    check: Check::File(check_empty),
};

pub(super) const EXCEPT_WITH_NON_EXCEPTION_CLASSES: Rule = Rule {
    name: "except-with-non-exception-classes",
    summary: "except with something that is not an exception class",
    advice: "name exception classes or a tuple of them",
    origin: Origin::Ruff("B030"),
    exempt_roles: &[],
    check: Check::File(check_classes),
};

fn handler_type(ast: &Ast, handler: NodeId) -> Option<NodeId> {
    let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { type_, .. }) = ast.kind(handler)
    else {
        return None;
    };
    *type_
}

fn check_empty(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for handler in ast.of_kind(NodeType::ExceptHandler) {
        let Some(caught) = handler_type(ast, handler) else {
            continue;
        };
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(caught)
            && ast.list(*elts).is_empty()
        {
            let message = "`except ():` with an empty tuple does not catch anything";
            found.push(file, handler, message.to_owned());
        }
    }
}

fn check_classes(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for handler in ast.of_kind(NodeType::ExceptHandler) {
        let Some(caught) = handler_type(ast, handler) else {
            continue;
        };
        for expression in flatten(ast, caught) {
            if !matches!(
                ast.kind(expression),
                NodeKind::Expr(
                    Expr::Subscript { .. }
                        | Expr::Attribute { .. }
                        | Expr::Name { .. }
                        | Expr::Call { .. }
                )
            ) {
                let message = "`except` handlers should only name exception classes";
                found.push(file, expression, message.to_owned());
            }
        }
    }
}

fn elements(ast: &Ast, node: NodeId) -> Option<&[NodeId]> {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(node) {
        return Some(ast.list(*elts));
    }
    None
}

fn added(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId)> {
    if let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Add,
        right,
    }) = ast.kind(node)
    {
        return Some((*left, *right));
    }
    None
}

fn starred(ast: &Ast, node: NodeId) -> Option<NodeId> {
    if let NodeKind::Expr(Expr::Starred { value, .. }) = ast.kind(node) {
        return Some(*value);
    }
    None
}

struct Flattening {
    waiting: VecDeque<NodeId>,
    flattened: Vec<NodeId>,
}

impl Flattening {
    fn unpack(&mut self, ast: &Ast, value: NodeId) {
        if let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = ast.kind(value)
        {
            self.waiting.extend(ast.list(*elts).iter().copied());
        } else if added(ast, value).is_some() {
            self.waiting.push_back(value);
        } else {
            self.flattened.push(value);
        }
    }

    fn side(&mut self, ast: &Ast, side: NodeId) {
        if let Some(elements) = elements(ast, side) {
            self.waiting.extend(elements.iter().copied());
        } else if let Some(value) = starred(ast, side) {
            self.waiting.push_back(value);
        } else if added(ast, side).is_some() {
            self.waiting.push_back(side);
        } else {
            self.flattened.push(side);
        }
    }
}

fn flatten(ast: &Ast, caught: NodeId) -> Vec<NodeId> {
    let waiting = match elements(ast, caught) {
        Some(elements) => elements.iter().copied().collect(),
        None => VecDeque::from([caught]),
    };
    let mut flattening = Flattening {
        waiting,
        flattened: Vec::new(),
    };
    while let Some(node) = flattening.waiting.pop_front() {
        if let Some(value) = starred(ast, node) {
            flattening.unpack(ast, value);
        } else if let Some((left, right)) = added(ast, node) {
            flattening.side(ast, left);
            flattening.side(ast, right);
        } else {
            flattening.flattened.push(node);
        }
    }
    flattening.flattened
}

fn check_duplicates(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for statement in ast.of_kinds(&[NodeType::Try, NodeType::TryStar]) {
        let NodeKind::Stmt(Stmt::Try { handlers, .. } | Stmt::TryStar { handlers, .. }) =
            ast.kind(statement)
        else {
            continue;
        };
        let mut seen = HashSet::new();
        let caught = ast.list(*handlers).iter();
        for handler in caught.filter_map(|handler| handler_type(ast, *handler)) {
            for (name, expression) in named(ast, handler) {
                report_repeat(file, (&mut seen, name), expression, found);
            }
        }
    }
}

fn report_repeat(
    file: &FileContext<'_>,
    (seen, name): (&mut HashSet<String>, String),
    expression: NodeId,
    found: &mut Diagnostics,
) {
    if seen.contains(&name) {
        let message = format!("try block with duplicate exception `{name}`");
        found.push(file, expression, message);
    } else {
        seen.insert(name);
    }
}

fn named(ast: &Ast, caught: NodeId) -> Vec<(String, NodeId)> {
    let mut once = HashSet::new();
    let candidates = elements(ast, caught).map_or_else(|| vec![caught], <[NodeId]>::to_vec);
    candidates
        .into_iter()
        .filter_map(|node| Some((dotted(ast, node)?, node)))
        .filter(|(name, _)| once.insert(name.clone()))
        .collect()
}

fn dotted(ast: &Ast, node: NodeId) -> Option<String> {
    let mut parts = Vec::new();
    let mut head = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(head) {
        parts.push(ast.identifier(*attr));
        head = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(head) else {
        return None;
    };
    parts.push(ast.identifier(*id));
    parts.reverse();
    Some(parts.join("."))
}
