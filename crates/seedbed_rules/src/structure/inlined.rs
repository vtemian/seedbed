use std::borrow::Cow;

use seedbed_python::{Arg, Expr, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_semantic::{BindingKind, Place, Resolution, ScopeId};

use crate::structure::function::Function;

struct Given<'run> {
    positional: &'run [NodeId],
    keywords: &'run [NodeId],
}

struct Parameter {
    node: NodeId,
    position: Option<usize>,
    can_be_named: bool,
}

pub(super) fn bound_parameters(helper: Function<'_>, call: NodeId) -> Vec<Cow<'_, str>> {
    let ast = helper.file.ast;
    let NodeKind::Expr(Expr::Call { args, keywords, .. }) = ast.kind(call) else {
        return Vec::new();
    };
    let given = Given {
        positional: ast.list(*args),
        keywords: ast.list(*keywords),
    };
    let scope = scope_in(helper);
    let mut bound = Vec::new();
    for parameter in parameters(helper) {
        let NodeKind::Arg(Arg { arg, .. }) = ast.kind(parameter.node) else {
            continue;
        };
        let name = ast.identifier(*arg);
        let argument = argument_of(helper, &given, &parameter, &name);
        let is_plain = argument.is_some_and(|argument| {
            matches!(
                ast.kind(argument),
                NodeKind::Expr(Expr::Name { .. } | Expr::Constant { .. })
            )
        });
        if !is_plain || scope.is_some_and(|scope| is_rebound(helper, scope, &name)) {
            bound.push(name);
        }
    }
    bound
}

fn parameters(helper: Function<'_>) -> Vec<Parameter> {
    let ast = helper.file.ast;
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        ast.kind(helper.definition.node)
    else {
        return Vec::new();
    };
    let NodeKind::Arguments(arguments) = ast.kind(*args) else {
        return Vec::new();
    };
    let listed = |list: NodeList| ast.list(list).iter().copied();
    let only_positional = listed(arguments.posonlyargs).map(|node| (node, false));
    let either = listed(arguments.args).map(|node| (node, true));
    let positional = only_positional.chain(either).enumerate();
    let mut found: Vec<Parameter> = positional
        .map(|(position, (node, can_be_named))| Parameter {
            node,
            position: Some(position),
            can_be_named,
        })
        .collect();
    let collecting = [arguments.vararg, arguments.kwarg].into_iter().flatten();
    found.extend(collecting.map(|node| Parameter {
        node,
        position: None,
        can_be_named: false,
    }));
    found.extend(listed(arguments.kwonlyargs).map(|node| Parameter {
        node,
        position: None,
        can_be_named: true,
    }));
    found
}

fn argument_of(
    helper: Function<'_>,
    given: &Given<'_>,
    parameter: &Parameter,
    name: &str,
) -> Option<NodeId> {
    let ast = helper.file.ast;
    let is_starred =
        |argument: &NodeId| matches!(ast.kind(*argument), NodeKind::Expr(Expr::Starred { .. }));
    if let Some(position) = parameter.position {
        let before_a_star = given.positional.iter().position(is_starred);
        let plain = before_a_star.unwrap_or(given.positional.len());
        if position < plain {
            return given.positional.get(position).copied();
        }
        if before_a_star.is_some() {
            return None;
        }
    }
    if !parameter.can_be_named {
        return None;
    }
    given.keywords.iter().find_map(|keyword| {
        let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
            return None;
        };
        let is_it = ast.identifier(keyword.arg?) == name;
        is_it.then_some(keyword.value)
    })
}

fn scope_in(function: Function<'_>) -> Option<ScopeId> {
    let first = *function.body.first()?;
    function.file.semantic.scope_of(Place::file(first))
}

fn is_rebound(helper: Function<'_>, scope: ScopeId, name: &str) -> bool {
    let semantic = helper.file.semantic;
    let Some(symbol) = semantic.symbol_named(scope, name) else {
        return false;
    };
    semantic.symbol(symbol).bindings.iter().any(|binding| {
        let kind = semantic.binding(*binding).kind;
        kind != BindingKind::Parameter && kind != BindingKind::Declaration
    })
}

pub(super) fn is_shadowed(helper: Function<'_>, into: Function<'_>) -> bool {
    let Some(scope) = scope_in(into) else {
        return false;
    };
    let (ast, semantic) = (helper.file.ast, helper.file.semantic);
    let mut waiting = helper.body.to_vec();
    while let Some(node) = waiting.pop() {
        waiting.extend(ast.children(node));
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
            continue;
        };
        if is_outer(helper, node) && semantic.symbol_named(scope, &ast.identifier(*id)).is_some() {
            return true;
        }
    }
    false
}

fn is_outer(function: Function<'_>, name: NodeId) -> bool {
    let semantic = function.file.semantic;
    let Some(reference) = semantic.reference_at(Place::file(name)) else {
        return false;
    };
    match semantic.reference(reference).resolution {
        Resolution::Symbol(symbol) => semantic.symbol(symbol).scope == semantic.module_scope(),
        Resolution::ModuleAttribute
        | Resolution::Builtin
        | Resolution::BuiltinOrStar
        | Resolution::StarImport
        | Resolution::Unresolved => true,
        Resolution::ClassCell(_) | Resolution::ClassAttribute => false,
    }
}
