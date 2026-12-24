use seedbed_python::{Expr, NodeId, NodeKind, Pattern, Stmt};
use seedbed_python_ast::{Ast, Field};

use crate::house::cognitive_complexity::is_elif;

pub(crate) const MAX_STATEMENTS: usize = 15;
pub(crate) const MAX_BRANCHES: usize = 4;
pub(crate) const MAX_RETURNS: usize = 4;
pub(crate) const MAX_COMPLEXITY: usize = 5;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Inner {
    Skipped,
    Functions,
    Definitions,
}

pub(crate) fn statements(ast: &Ast, function: NodeId) -> usize {
    total(ast, function, Inner::Functions, statement_points)
}

pub(crate) fn branches(ast: &Ast, function: NodeId) -> usize {
    total(ast, function, Inner::Skipped, branch_points)
}

pub(crate) fn cyclomatic_complexity(ast: &Ast, function: NodeId) -> usize {
    1 + total(ast, function, Inner::Definitions, path_points)
}

pub(crate) fn returns(ast: &Ast, function: NodeId) -> Vec<NodeId> {
    let mut found = own_nodes(ast, function);
    found.retain(|node| matches!(ast.kind(*node), NodeKind::Stmt(Stmt::Return { .. })));
    found
}

pub(crate) fn has_yield(ast: &Ast, function: NodeId) -> bool {
    own_nodes(ast, function).into_iter().any(|node| {
        matches!(
            ast.kind(node),
            NodeKind::Expr(Expr::Yield { .. } | Expr::YieldFrom { .. })
        )
    })
}

fn body(ast: &Ast, function: NodeId) -> Vec<NodeId> {
    let children = ast.children(function);
    children
        .filter(|child| ast.field(*child) == Some(Field::Body))
        .collect()
}

fn own_nodes(ast: &Ast, function: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = body(ast, function);
    while let Some(node) = waiting.pop() {
        if ast.opens_scope(node) {
            let outside = |child: &NodeId| ast.field(*child) != Some(Field::Body);
            waiting.extend(ast.children(node).filter(outside));
            continue;
        }
        found.push(node);
        waiting.extend(ast.children(node));
    }
    found
}

fn total(
    ast: &Ast,
    function: NodeId,
    inner: Inner,
    points: fn(&Ast, NodeId, &NodeKind) -> usize,
) -> usize {
    let mut sum = 0;
    let mut waiting = body(ast, function);
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        sum += points(ast, node, kind);
        if is_entered(kind, inner) {
            waiting.extend(
                ast.children(node)
                    .filter(|child| holds_statements(ast.kind(*child))),
            );
        }
    }
    sum
}

fn is_entered(kind: &NodeKind, inner: Inner) -> bool {
    match kind {
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. }) => {
            inner != Inner::Skipped
        }
        NodeKind::Stmt(Stmt::ClassDef { .. }) => inner == Inner::Definitions,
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
        | NodeKind::TypeParam(_) => true,
    }
}

fn holds_statements(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(_) | NodeKind::ExceptHandler(_) | NodeKind::MatchCase(_)
    )
}

fn statement_points(ast: &Ast, node: NodeId, kind: &NodeKind) -> usize {
    let NodeKind::Stmt(statement) = kind else {
        return 1;
    };
    if matches!(
        statement,
        Stmt::Return { .. } | Stmt::For { .. } | Stmt::AsyncFor { .. }
    ) {
        return 0;
    }
    if let Stmt::Try {
        handlers,
        finalbody,
        ..
    }
    | Stmt::TryStar {
        handlers,
        finalbody,
        ..
    } = statement
    {
        let several = usize::from(handlers.len > 1);
        let last = usize::from(finalbody.len > 0) * 2;
        return 1 + several + last + has_else(ast, node, statement);
    }
    if matches!(statement, Stmt::If { .. }) {
        return 1 + has_else(ast, node, statement);
    }
    1
}

fn branch_points(ast: &Ast, node: NodeId, kind: &NodeKind) -> usize {
    let NodeKind::Stmt(statement) = kind else {
        return 1;
    };
    let last = if let Stmt::Try { finalbody, .. } | Stmt::TryStar { finalbody, .. } = statement {
        finalbody.len
    } else {
        0
    };
    usize::from(is_test(statement)) + usize::from(last > 0) + has_else(ast, node, statement)
}

fn path_points(ast: &Ast, node: NodeId, kind: &NodeKind) -> usize {
    match kind {
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. }) => 1,
        NodeKind::Stmt(statement @ (Stmt::Try { .. } | Stmt::TryStar { .. })) => {
            has_else(ast, node, statement)
        }
        NodeKind::Stmt(statement) => usize::from(is_test(statement)),
        NodeKind::MatchCase(_) => usize::from(!is_default_case(ast, node)),
        NodeKind::ExceptHandler(_) => 1,
        NodeKind::Mod(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => 0,
    }
}

fn is_test(statement: &Stmt) -> bool {
    matches!(
        statement,
        Stmt::If { .. } | Stmt::For { .. } | Stmt::AsyncFor { .. } | Stmt::While { .. }
    )
}

fn has_else(ast: &Ast, node: NodeId, statement: &Stmt) -> usize {
    let (Stmt::If { orelse, .. }
    | Stmt::For { orelse, .. }
    | Stmt::AsyncFor { orelse, .. }
    | Stmt::While { orelse, .. }
    | Stmt::Try { orelse, .. }
    | Stmt::TryStar { orelse, .. }) = statement
    else {
        return 0;
    };
    let first = ast.list(*orelse).first();
    usize::from(first.is_some_and(|first| !is_chained(ast, node, *first)))
}

fn is_chained(ast: &Ast, node: NodeId, child: NodeId) -> bool {
    ast.is_sole_orelse_if(node, child) && is_elif(ast, child)
}

fn is_default_case(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::MatchCase(case) = ast.kind(node) else {
        return false;
    };
    let Some(NodeKind::Stmt(Stmt::Match { cases, .. })) = ast.parent(node).map(|one| ast.kind(one))
    else {
        return false;
    };
    let is_last = ast.list(*cases).last().map(|last| last.0) == Some(node.0);
    is_last && case.guard.is_none() && matches_anything(ast, case.pattern)
}

fn matches_anything(ast: &Ast, pattern: NodeId) -> bool {
    let mut waiting = vec![pattern];
    while let Some(one) = waiting.pop() {
        match ast.kind(one) {
            NodeKind::Pattern(Pattern::MatchAs { pattern: None, .. }) => return true,
            NodeKind::Pattern(Pattern::MatchAs {
                pattern: Some(inner),
                ..
            }) => waiting.push(*inner),
            NodeKind::Pattern(Pattern::MatchOr { patterns }) => {
                waiting.extend(ast.list(*patterns));
            }
            NodeKind::Pattern(_)
            | NodeKind::Mod(_)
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
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use seedbed_python::NodeId;
    use seedbed_python_ast::Ast;

    use super::{branches, cyclomatic_complexity, has_yield, returns, statements};

    fn read(body: &str) -> (Ast, NodeId) {
        let source = format!("def f():\n{body}");
        let ast = Ast::read(source.into_bytes()).unwrap_or_else(|_| panic!("{body} parses"));
        let function = ast.functions().next().expect("the function");
        (ast, function)
    }

    #[test]
    fn sizes_are_those_ruff_gives() {
        for (body, expected) in [
            (" return 1", (0, 0, 1, 1)),
            (" g()", (1, 0, 0, 1)),
            (" 'doc'", (1, 0, 0, 1)),
            (" with a: g()", (2, 0, 0, 1)),
            (" for i in a: g()", (1, 1, 0, 2)),
            (" for i in a: g()\n else: g()", (2, 2, 0, 2)),
            (" while a: g()", (2, 1, 0, 2)),
            (" while a: g()\n else: g()", (3, 2, 0, 2)),
            (" match a:\n  case 1: g()\n  case _: g()", (5, 2, 0, 2)),
            (" match a:\n  case _: g()", (3, 1, 0, 1)),
            (" match a:\n  case 1: g()\n  case _ if x: g()", (5, 2, 0, 3)),
            (" match a:\n  case 1: g()\n  case x: g()", (5, 2, 0, 2)),
            (" match a:\n  case 1: g()\n  case 3 | _: g()", (5, 2, 0, 2)),
            (" match a:\n  case 1: g()\n  case _ as x: g()", (5, 2, 0, 2)),
            (" try: g()\n except A: g()", (4, 1, 0, 2)),
            (" try: g()\n except* A: g()", (4, 1, 0, 2)),
            (" try: g()\n except A: g()\n except B: g()", (7, 2, 0, 3)),
            (" try: g()\n except A: g()\n else: g()", (6, 2, 0, 3)),
            (" try: g()\n finally: g()", (5, 1, 0, 1)),
            (" if a: g()\n elif b: g()\n else: g()", (6, 3, 0, 3)),
            (" if a: g()\n else:\n  if b: g()", (5, 3, 0, 3)),
            (" def q():\n  if a: g()", (3, 0, 0, 3)),
            (" def q():\n  g()\n  return 1", (2, 0, 0, 2)),
            (
                " class Q:\n  if a:\n   def z(self): g()\n  def y(self):\n   if a: g()",
                (1, 0, 0, 5),
            ),
            (
                " def q(): return 1\n with a: return 2\n return 3",
                (2, 0, 2, 2),
            ),
        ] {
            let (ast, function) = read(body);
            let found = (
                statements(&ast, function),
                branches(&ast, function),
                returns(&ast, function).len(),
                cyclomatic_complexity(&ast, function),
            );
            assert_eq!(found, expected, "{body}");
        }
    }

    #[test]
    fn a_yield_belongs_to_the_function_it_runs_in() {
        for (body, expected) in [
            (" yield", true),
            (" x = yield from a", true),
            (" def q(): yield", false),
            (" return lambda: (yield)", false),
            (" return lambda x=(yield): x", true),
            (" def q(x=(yield)): pass", true),
            (" @(yield)\n def q(): pass", true),
            (" def q(x: (yield)): pass", true),
            (" class Q((yield)): pass", true),
            (" class Q:\n  x = lambda: (yield)", false),
        ] {
            let (ast, function) = read(body);
            assert_eq!(has_yield(&ast, function), expected, "{body}");
        }
    }
}
