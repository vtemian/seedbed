use std::collections::HashSet;

use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{BindingId, BindingKind, Place, ScopeId, ScopeKind, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::target_version;
use crate::ruff::typing_context::{callable, decorators};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Method,
    ClassMethod,
    StaticMethod,
    NewMethod,
    Lambda,
}

pub(super) const UNUSED_FUNCTION_ARGUMENT: Rule = Rule {
    name: "unused-function-argument",
    summary: "a function argument that is never used",
    advice: "remove it, or name it with a leading underscore",
    origin: Origin::Ruff("ARG001"),
    exempt_roles: &[Role::Test],
    check: Check::File(function_arguments),
};

pub(super) const UNUSED_METHOD_ARGUMENT: Rule = Rule {
    name: "unused-method-argument",
    summary: "a method argument that is never used",
    advice: "remove it, or name it with a leading underscore",
    origin: Origin::Ruff("ARG002"),
    exempt_roles: &[Role::Test],
    check: Check::File(method_arguments),
};

pub(super) const UNUSED_CLASS_METHOD_ARGUMENT: Rule = Rule {
    name: "unused-class-method-argument",
    summary: "a class method argument that is never used",
    advice: "remove it, or name it with a leading underscore",
    origin: Origin::Ruff("ARG003"),
    exempt_roles: &[Role::Test],
    check: Check::File(class_method_arguments),
};

pub(super) const UNUSED_STATIC_METHOD_ARGUMENT: Rule = Rule {
    name: "unused-static-method-argument",
    summary: "a static method argument that is never used",
    advice: "remove it, or name it with a leading underscore",
    origin: Origin::Ruff("ARG004"),
    exempt_roles: &[Role::Test],
    check: Check::File(static_method_arguments),
};

pub(super) const UNUSED_LAMBDA_ARGUMENT: Rule = Rule {
    name: "unused-lambda-argument",
    summary: "a lambda argument that is never used",
    advice: "remove it, or name it with a leading underscore",
    origin: Origin::Ruff("ARG005"),
    exempt_roles: &[Role::Test],
    check: Check::File(lambda_arguments),
};

fn function_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, &[Kind::Function], "function", found);
}

fn method_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, &[Kind::Method], "method", found);
}

fn class_method_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, &[Kind::ClassMethod], "class method", found);
}

fn static_method_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(
        file,
        &[Kind::StaticMethod, Kind::NewMethod],
        "static method",
        found,
    );
}

fn lambda_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    check(file, &[Kind::Lambda], "lambda", found);
}

fn check(file: &FileContext<'_>, wanted: &[Kind], noun: &str, found: &mut Diagnostics) {
    if target_version::is_stub(file) {
        return;
    }
    let linear = binding_facts::linear(file);
    let mut shared = None;
    for id in linear.finals() {
        let binding = file.semantic.binding(*id);
        if binding.kind != BindingKind::Parameter {
            continue;
        }
        let name = file.semantic.name(binding.name);
        let is_used = linear.is_used(*id) && !(name == "__class__" && only_cell_reads(file, *id));
        if is_used || binding_facts::is_dummy(name) {
            continue;
        }
        let shared = shared.get_or_insert_with(|| Shared::new(file));
        if !shared.reading_locals.contains(&binding.written_in)
            && !shared.declared.contains(&(binding.written_in, name))
            && is_reported(file, *id, wanted)
        {
            let message = format!("unused {noun} argument: `{name}`");
            found.push_range(&file.place, binding.range, message);
        }
    }
}

struct Shared<'a> {
    reading_locals: HashSet<ScopeId>,
    declared: HashSet<(ScopeId, &'a str)>,
}

impl<'a> Shared<'a> {
    fn new(file: &FileContext<'a>) -> Self {
        let mut declared = HashSet::new();
        for node in file.ast.of_kinds(&[NodeType::Global, NodeType::Nonlocal]) {
            let Some(scope) = file.semantic.scope_of(Place::file(node)) else {
                continue;
            };
            let text = file.ast.text(file.ast.range(node));
            declared.extend(
                text.split(|found: char| found == ',' || found == '\\' || found.is_whitespace())
                    .filter(|word| !word.is_empty())
                    .skip(1)
                    .map(|word| (scope, word)),
            );
        }
        Self {
            reading_locals: scopes_reading_locals(file),
            declared,
        }
    }
}

fn only_cell_reads(file: &FileContext<'_>, id: BindingId) -> bool {
    let linear = binding_facts::linear(file);
    file.semantic
        .references()
        .zip(linear.targets())
        .filter(|(_, target)| **target == Target::Binding(id))
        .all(|((_, reference), _)| is_read_in_class_lambda(file, reference.scope))
}

fn is_read_in_class_lambda(file: &FileContext<'_>, from: ScopeId) -> bool {
    let mut in_lambda = false;
    let mut next = Some(from);
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        in_lambda |= scope.kind == ScopeKind::Lambda;
        if in_lambda && scope.kind == ScopeKind::Class {
            return true;
        }
        next = scope.parent;
    }
    false
}

fn scopes_reading_locals(file: &FileContext<'_>) -> HashSet<ScopeId> {
    let mut scopes = HashSet::new();
    for call in file.ast.of_kind(NodeType::Call) {
        let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(call) else {
            continue;
        };
        if is_name(file.ast, *func, "locals") {
            scopes.extend(file.semantic.scope_of(Place::file(call)));
        }
    }
    scopes
}

fn is_name(ast: &Ast, node: NodeId, expected: &str) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == expected)
}

fn is_reported(file: &FileContext<'_>, id: BindingId, wanted: &[Kind]) -> bool {
    let binding = file.semantic.binding(id);
    let scope = file.semantic.scope(binding.written_in);
    let ast = file.semantic.tree(file.ast, scope.place);
    if scope.kind == ScopeKind::Lambda {
        return wanted.contains(&Kind::Lambda);
    }
    if scope.kind != ScopeKind::Function || scope.place.quoted.is_some() {
        return false;
    }
    let function = scope.place.node;
    let kind = classify(file, function, is_in_class(file, scope.parent));
    if !wanted.contains(&kind) || is_skipped(file, function, kind) {
        return false;
    }
    let is_bound_first = matches!(kind, Kind::Method | Kind::ClassMethod | Kind::NewMethod);
    !is_bound_first || first_parameter(ast, function) != Some(binding.place.node.0)
}

fn is_in_class(file: &FileContext<'_>, parent: Option<ScopeId>) -> bool {
    let mut next = parent;
    while let Some(id) = next {
        let scope = file.semantic.scope(id);
        if scope.kind != ScopeKind::TypeParameters {
            return scope.kind == ScopeKind::Class;
        }
        next = scope.parent;
    }
    false
}

fn first_parameter(ast: &Ast, function: NodeId) -> Option<u32> {
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        ast.kind(function)
    else {
        return None;
    };
    let NodeKind::Arguments(parts) = ast.kind(*args) else {
        return None;
    };
    ast.list(parts.posonlyargs)
        .iter()
        .chain(ast.list(parts.args))
        .chain(ast.list(parts.kwonlyargs))
        .next()
        .map(|first| first.0)
}

fn classify(file: &FileContext<'_>, function: NodeId, in_class: bool) -> Kind {
    if !in_class {
        return Kind::Function;
    }
    let is_decorated = |names: [&str; 2]| {
        decorators(file.ast, function)
            .iter()
            .any(|decorator| denotes(file, callable(file.ast, *decorator), &names))
    };
    if is_decorated(["builtins.staticmethod", "abc.abstractstaticmethod"]) {
        Kind::StaticMethod
    } else if is_decorated(["builtins.classmethod", "abc.abstractclassmethod"]) {
        Kind::ClassMethod
    } else {
        match file.ast.function_name(function).as_deref() {
            Some("__new__") => Kind::NewMethod,
            Some("__init_subclass__" | "__class_getitem__") => Kind::ClassMethod,
            _ => Kind::Method,
        }
    }
}

fn denotes(file: &FileContext<'_>, node: NodeId, names: &[&str]) -> bool {
    let qualified = file.semantic.qualified_name(file.ast, Place::file(node));
    if let Some(found) = qualified {
        return names.iter().any(|name| found.is(name));
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node) else {
        return false;
    };
    let text = &*file.ast.identifier(*id);
    let is_listed = names
        .iter()
        .any(|name| name.strip_prefix("builtins.") == Some(text));
    is_listed && is_unbound_builtin(file, node)
}

fn is_unbound_builtin(file: &FileContext<'_>, node: NodeId) -> bool {
    let name = file.ast.text(file.ast.range(node));
    let mut next = file.semantic.scope_of(Place::file(node));
    while let Some(id) = next {
        if file
            .semantic
            .symbol_named(id, name)
            .is_some_and(|symbol| !file.semantic.symbol(symbol).bindings.is_empty())
        {
            return false;
        }
        next = file.semantic.scope(id).parent;
    }
    true
}

fn is_skipped(file: &FileContext<'_>, function: NodeId, kind: Kind) -> bool {
    if is_stub_body(file, function) || is_stub_with_variable(file, function) {
        return true;
    }
    let has_typing = |name: &str| {
        decorators(file.ast, function)
            .iter()
            .any(|decorator| binding_facts::is_typing(file, *decorator, name))
    };
    if has_typing("overload") {
        return true;
    }
    if matches!(kind, Kind::Function) {
        return false;
    }
    let name = file.ast.function_name(function).unwrap_or_default();
    let is_plain_magic = kind != Kind::NewMethod
        && name.starts_with("__")
        && name.ends_with("__")
        && !matches!(&*name, "__init__" | "__call__");
    let is_abstract = decorators(file.ast, function).iter().any(|decorator| {
        denotes(
            file,
            *decorator,
            &[
                "abc.abstractmethod",
                "abc.abstractclassmethod",
                "abc.abstractstaticmethod",
                "abc.abstractproperty",
            ],
        )
    });
    is_plain_magic || is_abstract || has_typing("override")
}

fn body_of(ast: &Ast, function: NodeId) -> &[NodeId] {
    let NodeKind::Stmt(Stmt::FunctionDef { body, .. } | Stmt::AsyncFunctionDef { body, .. }) =
        ast.kind(function)
    else {
        return &[];
    };
    ast.list(*body)
}

fn is_stub_body(file: &FileContext<'_>, function: NodeId) -> bool {
    body_of(file.ast, function)
        .iter()
        .all(|statement| is_stub_statement(file, *statement))
}

fn is_stub_statement(file: &FileContext<'_>, statement: NodeId) -> bool {
    let kind = file.ast.kind(statement);
    if let NodeKind::Stmt(Stmt::Expr { value }) = kind {
        return matches!(
            file.ast.constant(*value),
            Some(Constant::Text(_) | Constant::Ellipsis)
        );
    }
    if let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = kind {
        return denotes(
            file,
            callable(file.ast, *exc),
            &["builtins.NotImplementedError", "builtins.NotImplemented"],
        );
    }
    matches!(kind, NodeKind::Stmt(Stmt::Pass))
}

fn is_stub_with_variable(file: &FileContext<'_>, function: NodeId) -> bool {
    let body = body_of(file.ast, function);
    let rest = match body.first().map(|first| file.ast.kind(*first)) {
        Some(NodeKind::Stmt(Stmt::Expr { value }))
            if matches!(file.ast.constant(*value), Some(Constant::Text(_))) =>
        {
            &body[1..]
        }
        _ => body,
    };
    let [assign, raise] = rest else {
        return false;
    };
    let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = file.ast.kind(*assign) else {
        return false;
    };
    let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = file.ast.kind(*raise) else {
        return false;
    };
    let is_text = matches!(file.ast.constant(*value), Some(Constant::Text(_)))
        || matches!(
            file.ast.kind(*value),
            NodeKind::Expr(Expr::JoinedStr { .. })
        );
    let NodeKind::Expr(Expr::Call { func, args, .. }) = file.ast.kind(*exc) else {
        return false;
    };
    let ([target], [argument]) = (file.ast.list(*targets), file.ast.list(*args)) else {
        return false;
    };
    let named = |node: NodeId| {
        let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node) else {
            return None;
        };
        Some(file.ast.identifier(*id))
    };
    is_text
        && denotes(file, *func, &["builtins.NotImplementedError"])
        && named(*argument) == named(*target)
}
