use seedbed_project::{Definition, Role};
use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;

use crate::diagnostic::ProjectDiagnostics;
use crate::message::Message;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;
use crate::structure::function::{
    Function, Owner, functions, is_compound, is_stub, only_call, shared_definitions,
};

const MIN_STATEMENTS: usize = 3;

const EXEMPT_DECORATORS: [&str; 9] = [
    "abstractmethod",
    "cache",
    "cached_property",
    "fixture",
    "lru_cache",
    "overload",
    "property",
    "register",
    "singledispatch",
];

pub(crate) const SHORT_FUNCTIONS: Rule = Rule {
    name: "short-functions",
    summary: "private or nested function of under three statements with one call",
    advice: "inline the helper at its one call site",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::Project(check),
};

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let shared = shared_definitions(project);
    let candidates = functions(project).filter(is_short);
    for function in candidates.filter(|function| !function.shares_its_name(&shared)) {
        let Some(site) = only_call(project.index, &function) else {
            continue;
        };
        let kind = if function.owner() == Owner::Function {
            "nested"
        } else {
            "private"
        };
        let caller = &project.files[site.file.at()];
        let line = caller
            .place
            .lines
            .position(caller.ast.range(site.node).start);
        let message = Message::from(format!("{kind} '{}' has ", function.name))
            .below_minimum(function.definition.statements)
            .text(&format!(
                " statement(s) (need >= {MIN_STATEMENTS}); inline it at {}",
                caller.place.path
            ))
            .line(":", line.line);
        let subject = function.report_subject();
        found.push_named(function.file, function.definition.node, &subject, message);
    }
}

fn is_short(function: &Function<'_>) -> bool {
    let ast = function.file.ast;
    function.definition.statements < MIN_STATEMENTS
        && !function.is_dunder()
        && function.owner() != Owner::Class
        && !function
            .body
            .iter()
            .any(|statement| is_compound(ast.kind(*statement)))
        && !is_stub(function.file, function.body)
        && !is_exempt_by_decorator(ast, function.definition)
}

fn is_exempt_by_decorator(ast: &Ast, definition: &Definition) -> bool {
    definition.decorators.iter().any(|decorator| {
        if decorator.is_half_read {
            return true;
        }
        let written = last_name(ast, decorator.node);
        let denoted = decorator.names.iter();
        let denoted = denoted.filter_map(|name| name.rsplit('.').next().map(str::to_owned));
        written
            .into_iter()
            .chain(denoted)
            .any(|name| EXEMPT_DECORATORS.contains(&name.as_str()))
    })
}

fn last_name(ast: &Ast, decorator: NodeId) -> Option<String> {
    let applied = if let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(decorator) {
        *func
    } else {
        decorator
    };
    if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(applied) {
        return Some(ast.identifier(*id).into_owned());
    }
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(applied) {
        return Some(ast.identifier(*attr).into_owned());
    }
    None
}
