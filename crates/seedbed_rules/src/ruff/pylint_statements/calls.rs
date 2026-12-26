use seedbed_python::{Arguments, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Resolution, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::method_kind::{self, MethodKind};
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SUPER_WITHOUT_BRACKETS: Rule = Rule {
    name: "super-without-brackets",
    summary: "super used without calling it",
    advice: "write super()",
    origin: Origin::Ruff("PLW0245"),
    exempt_roles: &[],
    check: Check::File(bare_super),
};

pub(super) const UNNECESSARY_LAMBDA: Rule = Rule {
    name: "unnecessary-lambda",
    summary: "a lambda that only passes its arguments on",
    advice: "use the called function itself",
    origin: Origin::Ruff("PLW0108"),
    exempt_roles: &[],
    check: Check::File(lambdas),
};

fn bare_super(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let NodeKind::Expr(Expr::Attribute { value, .. }) = site.ast.kind(call.func) else {
            continue;
        };
        let NodeKind::Expr(Expr::Name { id, .. }) = site.ast.kind(*value) else {
            continue;
        };
        if site.ast.identifier(*id) == "super" && is_in_method(file, site, *value) {
            let message = "`super` call is missing parentheses".to_owned();
            found.push_range(&file.place, site.range(*value), message);
        }
    }
}

fn is_in_method(file: &FileContext<'_>, site: Site<'_>, name: NodeId) -> bool {
    let place = site.place(name);
    let is_builtin = file.semantic.reference_at(place).is_some_and(|reference| {
        matches!(
            file.semantic.reference(reference).resolution,
            Resolution::Builtin | Resolution::BuiltinOrStar
        )
    });
    if !is_builtin {
        return false;
    }
    let Some(scope) = file.semantic.scope_of(place) else {
        return false;
    };
    let mut scope = file.semantic.scope(scope);
    while scope.kind == ScopeKind::Annotation
        && is_outside_header(file, site, name)
        && let Some(parent) = scope.parent
    {
        scope = file.semantic.scope(parent);
    }
    if scope.kind != ScopeKind::Function {
        return false;
    }
    let kind = method_kind::method_kind(file, scope.place.node);
    kind.is_some_and(|kind| kind != MethodKind::New)
}

fn is_outside_header(file: &FileContext<'_>, site: Site<'_>, name: NodeId) -> bool {
    let written = site
        .quoted
        .map_or(name, |quoted| file.semantic.quoted_root(quoted));
    let statement = file.ast.enclosing_statement(written);
    statement.is_some_and(|statement| {
        !matches!(
            file.ast.kind(statement),
            NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
        )
    })
}

fn lambdas(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Lambda) {
        let NodeKind::Expr(Expr::Lambda { args, body }) = site.ast.kind(site.node) else {
            continue;
        };
        let Some(call) = call_arguments::call(site.ast, *body) else {
            continue;
        };
        let NodeKind::Arguments(parameters) = site.ast.kind(*args) else {
            continue;
        };
        if is_forwarded(site.ast, parameters, call)
            && !uses_own_names(file, site, (*body, call.func))
        {
            let message = "lambda may be unnecessary; consider inlining inner function".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_forwarded(ast: &Ast, parameters: &Arguments, call: Call<'_>) -> bool {
    if let NodeKind::Expr(Expr::Attribute { value, .. }) = ast.kind(call.func)
        && call_arguments::call(ast, *value).is_some()
    {
        return false;
    }
    if parameters.args.len > 0 && parameters.defaults.len > 0 {
        return false;
    }
    let mut starred = Vec::new();
    let mut plain = Vec::new();
    for argument in call.args {
        if let NodeKind::Expr(Expr::Starred { value, .. }) = ast.kind(*argument) {
            starred.push(*value);
        } else {
            plain.push(*argument);
        }
    }
    let keywords: Vec<NodeId> = call
        .keywords
        .iter()
        .filter_map(|keyword| call_arguments::keyword_parts(ast, *keyword))
        .map(|(_, value)| value)
        .collect();
    let named = ast.list(parameters.args);
    is_passed_on(ast, parameters.kwarg, &keywords)
        && is_passed_on(ast, parameters.vararg, &starred)
        && named.len() == plain.len()
        && named
            .iter()
            .zip(plain)
            .all(|(parameter, argument)| is_named_as(ast, *parameter, argument))
}

fn is_passed_on(ast: &Ast, parameter: Option<NodeId>, arguments: &[NodeId]) -> bool {
    match (parameter, arguments) {
        (None, []) => true,
        (Some(parameter), [argument]) => is_named_as(ast, parameter, *argument),
        _ => false,
    }
}

fn is_named_as(ast: &Ast, parameter: NodeId, argument: NodeId) -> bool {
    let (NodeKind::Arg(parameter), NodeKind::Expr(Expr::Name { id, .. })) =
        (ast.kind(parameter), ast.kind(argument))
    else {
        return false;
    };
    ast.identifier(parameter.arg) == ast.identifier(*id)
}

fn uses_own_names(file: &FileContext<'_>, site: Site<'_>, (body, func): (NodeId, NodeId)) -> bool {
    let own = file.semantic.scope_of(site.place(body));
    let mut waiting = vec![func];
    while let Some(node) = waiting.pop() {
        let symbol = file
            .semantic
            .reference_at(site.place(node))
            .map(|reference| file.semantic.reference(reference).resolution);
        if let Some(Resolution::Symbol(symbol)) = symbol
            && matches!(site.ast.kind(node), NodeKind::Expr(Expr::Name { .. }))
            && Some(file.semantic.symbol(symbol).scope) == own
        {
            return true;
        }
        waiting.extend(site.ast.children(node));
    }
    false
}
