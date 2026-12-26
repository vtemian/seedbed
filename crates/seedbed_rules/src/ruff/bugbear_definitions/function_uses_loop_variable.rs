use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use seedbed_python::{Arg, Expr, ExprContext, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const FUNCTION_USES_LOOP_VARIABLE: Rule = Rule {
    name: "function-uses-loop-variable",
    summary: "a function in a loop uses a loop variable it does not bind",
    advice: "bind it as a parameter default: lambda x=x",
    origin: Origin::Ruff("B023"),
    exempt_roles: &[],
    check: Check::File(check),
};

type Names<'ast> = HashSet<Cow<'ast, str>>;

#[derive(Clone, Copy)]
struct Link {
    around: NodeId,
    outer: Option<usize>,
}

#[derive(Default)]
struct Loops {
    links: Vec<Link>,
    known: HashMap<u32, Option<usize>>,
}

#[derive(Default)]
struct Search<'ast> {
    loops: Loops,
    assigned: HashMap<u32, Names<'ast>>,
    reported: HashSet<u32>,
}

impl<'ast> Search<'ast> {
    fn is_assigned(&mut self, ast: &'ast Ast, mut around: Option<usize>, name: &str) -> bool {
        while let Some(link) = around.and_then(|index| self.loops.links.get(index).copied()) {
            let assigned = self
                .assigned
                .entry(link.around.0)
                .or_insert_with(|| assigned_names(ast, link.around));
            if assigned.contains(name) {
                return true;
            }
            around = link.outer;
        }
        false
    }
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    let loops = [
        NodeType::For,
        NodeType::AsyncFor,
        NodeType::While,
        NodeType::ListComp,
        NodeType::SetComp,
        NodeType::DictComp,
        NodeType::GeneratorExp,
    ];
    if ast.of_kinds(&loops).next().is_none() {
        return;
    }
    let collectors = [
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::Lambda,
    ];
    let mut search = Search::default();
    for function in ast.of_kinds(&collectors) {
        if !is_collector(ast, function) {
            continue;
        }
        let around = loops_around(ast, &mut search.loops, function);
        if around.is_some() {
            check_function(file, (function, around), &mut search, found);
        }
    }
}

fn check_function<'ast>(
    file: &FileContext<'ast>,
    (function, around): (NodeId, Option<usize>),
    search: &mut Search<'ast>,
    found: &mut Diagnostics,
) {
    let ast = file.ast;
    let free = free_names(ast, function);
    for (node, name) in free {
        let is_reassigned = search.is_assigned(ast, around, &name);
        if is_reassigned && search.reported.insert(node.0) {
            let message = format!("function definition does not bind loop variable `{name}`");
            found.push(file, node, message);
        }
    }
}

fn is_loop(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Stmt(Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. })
            | NodeKind::Expr(
                Expr::ListComp { .. }
                    | Expr::SetComp { .. }
                    | Expr::DictComp { .. }
                    | Expr::GeneratorExp { .. }
            )
    )
}

fn is_collector(ast: &Ast, node: NodeId) -> bool {
    let kind = ast.kind(node);
    matches!(
        kind,
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
    ) || (matches!(kind, NodeKind::Expr(Expr::Lambda { .. })) && !is_safe_lambda(ast, node))
}

fn loops_around(ast: &Ast, loops: &mut Loops, function: NodeId) -> Option<usize> {
    let mut path = Vec::new();
    let mut node = function;
    let mut around = None;
    while let Some(parent) = ast.parent(node) {
        if let Some(known) = loops.known.get(&node.0) {
            around = *known;
            break;
        }
        path.push((node, parent));
        if is_collector(ast, parent) {
            break;
        }
        node = parent;
    }
    for (node, parent) in path.into_iter().rev() {
        if is_loop(ast, parent) {
            loops.links.push(Link {
                around: parent,
                outer: around,
            });
            around = Some(loops.links.len() - 1);
        }
        loops.known.insert(node.0, around);
    }
    around
}

fn is_safe_lambda(ast: &Ast, lambda: NodeId) -> bool {
    let Some(parent) = ast.parent(lambda) else {
        return false;
    };
    let kind = ast.kind(parent);
    let is_returned = matches!(kind, NodeKind::Stmt(Stmt::Return { .. }));
    let is_called = matches!(
        kind,
        NodeKind::Expr(Expr::Call { func, .. })
            if func.0 == lambda.0 || consumes_lambdas(ast, *func)
    );
    let is_key = matches!(
        kind,
        NodeKind::Keyword(keyword)
            if keyword.arg.is_some_and(|arg| ast.identifier(arg) == "key")
                && ast.parent(parent).is_some_and(|call| is_call(ast, call))
    );
    is_returned || is_called || is_key
}

fn is_call(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Call { .. }))
}

fn consumes_lambdas(ast: &Ast, func: NodeId) -> bool {
    let kind = ast.kind(func);
    matches!(
        kind,
        NodeKind::Expr(Expr::Name { id, .. })
            if matches!(&*ast.identifier(*id), "filter" | "reduce" | "map")
    ) || matches!(
        kind,
        NodeKind::Expr(Expr::Attribute { value, attr, .. })
            if ast.identifier(*attr) == "reduce" && is_functools(ast, *value)
    )
}

fn is_functools(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "functools"
    )
}

fn free_names(ast: &Ast, function: NodeId) -> Vec<(NodeId, Cow<'_, str>)> {
    let mut parameters = Names::new();
    let mut waiting = Vec::new();
    for child in ast.children(function) {
        if ast.field(child) == Some(Field::Body) {
            waiting.push(child);
        }
        if ast.field(child) == Some(Field::Args) {
            parameters.extend(
                ast.children(child)
                    .filter_map(|arg| argument_name(ast, arg)),
            );
        }
    }
    let mut loaded = Vec::new();
    let mut stored = Names::new();
    while let Some(node) = waiting.pop() {
        if let NodeKind::Expr(Expr::Name { id, ctx }) = ast.kind(node) {
            match ctx {
                ExprContext::Load => loaded.push((node, ast.identifier(*id))),
                ExprContext::Store => {
                    stored.insert(ast.identifier(*id));
                }
                ExprContext::Del => {}
            }
        }
        waiting.extend(ast.children(node));
    }
    loaded.retain(|(_, name)| !stored.contains(name) && !parameters.contains(name));
    loaded
}

fn argument_name(ast: &Ast, node: NodeId) -> Option<Cow<'_, str>> {
    if let NodeKind::Arg(Arg { arg, .. }) = ast.kind(node) {
        return Some(ast.identifier(*arg));
    }
    None
}

fn assigned_names(ast: &Ast, around: NodeId) -> Names<'_> {
    let mut names = Names::new();
    let mut waiting = vec![around];
    while let Some(node) = waiting.pop() {
        if matches!(
            ast.kind(node),
            NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
                | NodeKind::Expr(Expr::Lambda { .. })
        ) {
            continue;
        }
        for target in targets_of(ast, node) {
            add_targets(ast, target, &mut names);
        }
        waiting.extend(ast.children(node));
    }
    names
}

fn targets_of(ast: &Ast, node: NodeId) -> Vec<NodeId> {
    let kind = ast.kind(node);
    if let NodeKind::Stmt(Stmt::Assign { targets, .. }) = kind {
        return ast.list(*targets).to_vec();
    }
    if let NodeKind::Stmt(
        Stmt::AugAssign { target, .. }
        | Stmt::AnnAssign { target, .. }
        | Stmt::For { target, .. }
        | Stmt::AsyncFor { target, .. },
    ) = kind
    {
        return vec![*target];
    }
    if let NodeKind::Comprehension(comprehension) = kind {
        return vec![comprehension.target];
    }
    Vec::new()
}

fn add_targets<'ast>(ast: &'ast Ast, target: NodeId, names: &mut Names<'ast>) {
    let mut waiting = vec![target];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
            names.insert(ast.identifier(*id));
        }
        if let NodeKind::Expr(Expr::Starred { value, .. }) = kind {
            waiting.push(*value);
        }
        if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = kind {
            waiting.extend_from_slice(ast.list(*elts));
        }
    }
}
