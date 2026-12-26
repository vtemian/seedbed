use std::collections::BTreeMap;

use seedbed_python::{BoolOperator, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{BindingId, BindingKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::called_names;
use crate::ruff::returns_and_pie::function;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTIPLE_STARTS_ENDS_WITH: Rule = Rule {
    name: "multiple-starts-ends-with",
    summary: "startswith or endswith called several times",
    advice: "pass one tuple to one call",
    origin: Origin::Ruff("PIE810"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kind(NodeType::BoolOp) {
            let NodeKind::Expr(Expr::BoolOp { op, values }) = tree.ast.kind(node) else {
                continue;
            };
            if !matches!(op, BoolOperator::Or) {
                continue;
            }
            for method in repeated(file, tree, tree.ast.list(*values)) {
                let message = format!("call {method} once with a tuple");
                found.push_range(&file.place, tree.range(node), message);
            }
        }
    }
}

fn repeated(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    values: &[NodeId],
) -> impl Iterator<Item = String> {
    let mut calls = BTreeMap::new();
    for value in values {
        if let Some(key) = affix_call(file, tree, *value) {
            *calls.entry(key).or_insert(0_usize) += 1;
        }
    }
    calls
        .into_iter()
        .filter_map(|((method, _), count)| (count > 1).then_some(method))
}

fn affix_call(file: &FileContext<'_>, tree: Tree<'_>, call: NodeId) -> Option<(String, String)> {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return None;
    };
    if keywords.len != 0 {
        return None;
    }
    let [argument] = ast.list(*args) else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return None;
    };
    let method = ast.identifier(*attr);
    if method != "startswith" && method != "endswith" {
        return None;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
        return None;
    };
    if is_bound_to_tuple(file, tree, *argument) {
        return None;
    }
    Some((method.into_owned(), ast.identifier(*id).into_owned()))
}

fn is_bound_to_tuple(file: &FileContext<'_>, tree: Tree<'_>, argument: NodeId) -> bool {
    if !matches!(tree.ast.kind(argument), NodeKind::Expr(Expr::Name { .. })) {
        return false;
    }
    let semantic = file.semantic;
    let Some(reference) = semantic.reference_at(tree.place(argument)) else {
        return false;
    };
    let reaching = semantic.reaching(semantic.reference(reference));
    reaching
        .bindings
        .into_iter()
        .max_by_key(|id| semantic.binding(*id).range.start)
        .is_some_and(|id| is_tuple(file, id))
}

fn is_tuple(file: &FileContext<'_>, id: BindingId) -> bool {
    let binding = file.semantic.binding(id);
    if binding.place.quoted.is_some() {
        return false;
    }
    let (ast, node) = (file.ast, binding.place.node);
    match binding.kind {
        BindingKind::Parameter => is_tuple_parameter(file, node),
        BindingKind::Assignment | BindingKind::AnnotatedAssignment => is_tuple_target(file, node),
        BindingKind::NamedExpression => ast.parent(node).is_some_and(|parent| {
            matches!(
                ast.kind(parent),
                NodeKind::Expr(Expr::NamedExpr { value, .. }) if makes_tuple(file, *value)
            )
        }),
        BindingKind::With => is_tuple_context(file, node),
        BindingKind::Function => matches!(
            ast.kind(node),
            NodeKind::Stmt(
                Stmt::FunctionDef { returns: Some(returns), .. }
                | Stmt::AsyncFunctionDef { returns: Some(returns), .. }
            ) if annotates_tuple(file, *returns)
        ),
        BindingKind::TypeParameter
        | BindingKind::Class
        | BindingKind::TypeAlias
        | BindingKind::Import(_)
        | BindingKind::AugmentedAssignment
        | BindingKind::Declaration
        | BindingKind::For
        | BindingKind::Comprehension
        | BindingKind::MatchCapture
        | BindingKind::ExceptHandler
        | BindingKind::HandlerEnd
        | BindingKind::Deletion => false,
    }
}

fn is_tuple_parameter(file: &FileContext<'_>, parameter: NodeId) -> bool {
    let ast = file.ast;
    let Some(arguments) = ast.parent(parameter) else {
        return false;
    };
    let is_function = ast
        .parent(arguments)
        .is_some_and(|owner| function::is_function(ast, owner));
    let NodeKind::Arguments(arguments) = ast.kind(arguments) else {
        return false;
    };
    if !is_function {
        return false;
    }
    if arguments.vararg.is_some_and(|id| id.0 == parameter.0) {
        return true;
    }
    matches!(
        ast.kind(parameter),
        NodeKind::Arg(arg) if arg.annotation.is_some_and(|annotation| annotates_tuple(file, annotation))
    )
}

fn annotates_tuple(file: &FileContext<'_>, annotation: NodeId) -> bool {
    let written = if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(annotation) {
        *value
    } else {
        annotation
    };
    called_names::is_any(
        file,
        written,
        &["builtins.tuple", "typing.Tuple", "typing_extensions.Tuple"],
    )
}

fn is_tuple_target(file: &FileContext<'_>, target: NodeId) -> bool {
    let ast = file.ast;
    let Some(statement) = ast.enclosing_statement(target) else {
        return false;
    };
    let kind = ast.kind(statement);
    if let NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) = kind {
        return annotates_tuple(file, *annotation);
    }
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind else {
        return false;
    };
    ast.list(*targets)
        .iter()
        .find_map(|written| assigned_value(ast, target, (*written, *value)))
        .is_some_and(|value| makes_tuple(file, value))
}

fn is_tuple_context(file: &FileContext<'_>, target: NodeId) -> bool {
    let ast = file.ast;
    let Some(statement) = ast.enclosing_statement(target) else {
        return false;
    };
    ast.children(statement)
        .find_map(|item| {
            let NodeKind::WithItem(item) = ast.kind(item) else {
                return None;
            };
            assigned_value(ast, target, (item.optional_vars?, item.context_expr))
        })
        .is_some_and(|value| makes_tuple(file, value))
}

fn assigned_value(ast: &Ast, name: NodeId, pair: (NodeId, NodeId)) -> Option<NodeId> {
    let mut waiting = vec![pair];
    while let Some((target, value)) = waiting.pop() {
        if target.0 == name.0 {
            return Some(value);
        }
        if let (Some(targets), Some(values)) = (targets(ast, target), elements(ast, value)) {
            let pairs = targets.iter().copied().zip(values.iter().copied());
            waiting.extend(pairs);
        }
    }
    None
}

fn targets(ast: &Ast, node: NodeId) -> Option<&[NodeId]> {
    if let NodeKind::Expr(Expr::Tuple { elts, .. } | Expr::List { elts, .. }) = ast.kind(node) {
        return Some(ast.list(*elts));
    }
    None
}

fn elements(ast: &Ast, node: NodeId) -> Option<&[NodeId]> {
    if let NodeKind::Expr(Expr::Set { elts }) = ast.kind(node) {
        return Some(ast.list(*elts));
    }
    targets(ast, node)
}

fn makes_tuple(file: &FileContext<'_>, value: NodeId) -> bool {
    let ast = file.ast;
    if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(value) {
        return called_names::is_any(file, *func, &["builtins.tuple"]);
    }
    let mut waiting = vec![value];
    while let Some(node) = waiting.pop() {
        let NodeKind::Expr(expression) = ast.kind(node) else {
            return false;
        };
        if let Expr::NamedExpr { value, .. } = expression {
            waiting.push(*value);
        } else if let Expr::IfExp { body, orelse, .. } = expression {
            waiting.extend([*body, *orelse]);
        } else if let Expr::BoolOp { values, .. } = expression {
            waiting.extend_from_slice(ast.list(*values));
        } else if let Expr::BinOp {
            left, op, right, ..
        } = expression
            && matches!(op, seedbed_python::Operator::Add)
        {
            waiting.extend([*left, *right]);
        } else if !matches!(expression, Expr::Tuple { .. }) {
            return false;
        }
    }
    true
}
