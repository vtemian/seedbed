use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_project::Role;
use seedbed_python::{ExceptHandler, Expr, ExprContext, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{
    BindingId, BindingKind, DeclarationKind, Place, Reference, ReferenceKind, ScopeId, ScopeKind,
    Target, is_builtin,
};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::trees;
use crate::ruff::typing_context::decorators;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const DEFAULT_MINOR: u32 = 14;
const MAGIC_NAMES: &[&str] = &[
    "__doc__",
    "__name__",
    "__loader__",
    "__package__",
    "__spec__",
];

pub(super) const BUILTIN_VARIABLE_SHADOWING: Rule = Rule {
    name: "builtin-variable-shadowing",
    summary: "a variable, function or class named like a builtin",
    advice: "use another name",
    origin: Origin::Ruff("A001"),
    exempt_roles: &[],
    check: Check::File(variables),
};

pub(super) const BUILTIN_ARGUMENT_SHADOWING: Rule = Rule {
    name: "builtin-argument-shadowing",
    summary: "a function argument named like a builtin",
    advice: "use another name",
    origin: Origin::Ruff("A002"),
    exempt_roles: &[Role::Test],
    check: Check::File(arguments),
};

pub(super) const BUILTIN_ATTRIBUTE_SHADOWING: Rule = Rule {
    name: "builtin-attribute-shadowing",
    summary: "a class attribute that hides a builtin from the class body",
    advice: "use another name",
    origin: Origin::Ruff("A003"),
    exempt_roles: &[],
    check: Check::File(attributes),
};

pub(super) const BUILTIN_IMPORT_SHADOWING: Rule = Rule {
    name: "builtin-import-shadowing",
    summary: "an import named like a builtin",
    advice: "import it under another name",
    origin: Origin::Ruff("A004"),
    exempt_roles: &[],
    check: Check::File(imports),
};

pub(super) const BUILTIN_LAMBDA_ARGUMENT_SHADOWING: Rule = Rule {
    name: "builtin-lambda-argument-shadowing",
    summary: "a lambda argument named like a builtin",
    advice: "use another name",
    origin: Origin::Ruff("A006"),
    exempt_roles: &[],
    check: Check::File(lambda_arguments),
};

fn shadows(file: &FileContext<'_>, name: &str) -> bool {
    let minor = file
        .config
        .target
        .map_or(DEFAULT_MINOR, |target| target.minor);
    match name {
        "_IncompleteInputError" | "WindowsError" => false,
        "EncodingWarning" | "aiter" | "anext" => minor >= 10,
        "BaseExceptionGroup" | "ExceptionGroup" => minor >= 11,
        "PythonFinalizationError" => minor >= 13,
        _ => is_builtin(name),
    }
}

fn report_variable(file: &FileContext<'_>, name: &str, range: TextRange, found: &mut Diagnostics) {
    if shadows(file, name) && !MAGIC_NAMES.contains(&name) {
        let message = format!("variable `{name}` is shadowing a builtin");
        found.push_range(&file.place, range, message);
    }
}

fn variables(file: &FileContext<'_>, found: &mut Diagnostics) {
    let stores = class_stores(file);
    for tree in trees::with_quoted(file) {
        let is_written = std::ptr::eq(tree.ast, file.ast);
        for node in tree.ast.of_kind(NodeType::Name) {
            let NodeKind::Expr(Expr::Name {
                id,
                ctx: ExprContext::Store,
            }) = tree.ast.kind(node)
            else {
                continue;
            };
            let name = &*tree.ast.identifier(*id);
            if shadows(file, name) && !(is_written && is_class_attribute(file, &stores, node)) {
                report_variable(file, name, tree.range(node), found);
            }
        }
    }
    let kinds = [
        NodeType::FunctionDef,
        NodeType::AsyncFunctionDef,
        NodeType::ClassDef,
        NodeType::ExceptHandler,
    ];
    for node in file.ast.of_kinds(&kinds) {
        definition(file, node, found);
    }
}

fn definition(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    if let Some(name) = defined_name(file, node) {
        report_variable(file, &file.ast.identifier(name), name, found);
    }
}

fn defined_name(file: &FileContext<'_>, node: NodeId) -> Option<TextRange> {
    let kind = file.ast.kind(node);
    if let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = kind {
        return Some(*name);
    }
    if let NodeKind::Stmt(Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. }) =
        kind
    {
        return (!is_in_class(file, node)).then_some(*name);
    }
    if let NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { name, .. }) = kind {
        return *name;
    }
    None
}

fn is_in_class(file: &FileContext<'_>, node: NodeId) -> bool {
    file.semantic
        .scope_of(Place::file(node))
        .is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Class)
}

fn class_stores(file: &FileContext<'_>) -> HashMap<u32, bool> {
    let mut held = HashMap::new();
    let mut stores = HashMap::new();
    for (_, binding) in file.semantic.bindings() {
        if file.semantic.scope(binding.written_in).kind != ScopeKind::Class {
            continue;
        }
        let is_attribute = matches!(
            binding.kind,
            BindingKind::Assignment
                | BindingKind::AugmentedAssignment
                | BindingKind::AnnotatedAssignment
                | BindingKind::Declaration
                | BindingKind::MatchCapture
                | BindingKind::TypeAlias
        );
        let key = (binding.written_in, binding.name);
        let is_attribute = if binding.kind == BindingKind::Declaration {
            *held.entry(key).or_insert(is_attribute)
        } else {
            held.insert(key, is_attribute);
            is_attribute
        };
        if binding.place.quoted.is_none() {
            stores.insert(binding.place.node.0, is_attribute);
        }
    }
    stores
}

fn is_class_attribute(file: &FileContext<'_>, stores: &HashMap<u32, bool>, node: NodeId) -> bool {
    let scope = file.semantic.scope_of(Place::file(node));
    scope.is_some_and(|scope| file.semantic.scope(scope).kind == ScopeKind::Class)
        && stores.get(&node.0).copied().unwrap_or(true)
}

fn arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        check_arguments(file, function, found);
    }
}

fn check_arguments(file: &FileContext<'_>, function: NodeId, found: &mut Diagnostics) {
    let NodeKind::Stmt(Stmt::FunctionDef { args, .. } | Stmt::AsyncFunctionDef { args, .. }) =
        file.ast.kind(function)
    else {
        return;
    };
    let mut exempt = None;
    for (name, range) in parameters(file.ast, *args, true) {
        if !shadows(file, &name) {
            continue;
        }
        if !*exempt.get_or_insert_with(|| is_override_or_overload(file, function)) {
            let message = format!("argument `{name}` is shadowing a builtin");
            found.push_range(&file.place, range, message);
        }
    }
}

fn is_override_or_overload(file: &FileContext<'_>, function: NodeId) -> bool {
    decorators(file.ast, function).iter().any(|decorator| {
        binding_facts::is_typing(file, *decorator, "override")
            || binding_facts::is_typing(file, *decorator, "overload")
    })
}

fn parameters(
    ast: &Ast,
    arguments: NodeId,
    with_variadic: bool,
) -> impl Iterator<Item = (Cow<'_, str>, TextRange)> {
    parameter_nodes(ast, arguments, with_variadic).filter_map(move |parameter| {
        let NodeKind::Arg(arg) = ast.kind(parameter) else {
            return None;
        };
        Some((ast.identifier(arg.arg), arg.arg))
    })
}

fn parameter_nodes(
    ast: &Ast,
    arguments: NodeId,
    with_variadic: bool,
) -> impl Iterator<Item = NodeId> {
    let found = if let NodeKind::Arguments(found) = ast.kind(arguments) {
        Some(found)
    } else {
        None
    };
    found.into_iter().flat_map(move |found| {
        let variadic = [found.vararg, found.kwarg]
            .into_iter()
            .flatten()
            .filter(move |_| with_variadic);
        ast.list(found.posonlyargs)
            .iter()
            .chain(ast.list(found.args))
            .chain(ast.list(found.kwonlyargs))
            .copied()
            .chain(variadic)
    })
}

fn lambda_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    for tree in trees::with_quoted(file) {
        for lambda in tree.ast.of_kind(NodeType::Lambda) {
            let NodeKind::Expr(Expr::Lambda { args, .. }) = tree.ast.kind(lambda) else {
                continue;
            };
            for parameter in parameter_nodes(tree.ast, *args, false) {
                check_lambda_argument(file, (tree.ast, parameter), tree.range(parameter), found);
            }
        }
    }
}

fn check_lambda_argument(
    file: &FileContext<'_>,
    (ast, parameter): (&Ast, NodeId),
    range: TextRange,
    found: &mut Diagnostics,
) {
    let NodeKind::Arg(arg) = ast.kind(parameter) else {
        return;
    };
    let name = &*ast.identifier(arg.arg);
    if shadows(file, name) {
        let message = format!("lambda argument `{name}` is shadowing a builtin");
        found.push_range(&file.place, range, message);
    }
}

fn imports(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        let NodeKind::Stmt(Stmt::Import { names } | Stmt::ImportFrom { names, .. }) =
            file.ast.kind(node)
        else {
            continue;
        };
        for alias in file.ast.list(*names) {
            let NodeKind::Alias(alias) = file.ast.kind(*alias) else {
                continue;
            };
            let range = alias.asname.unwrap_or(alias.name);
            let name = file.ast.text(range);
            if shadows(file, name) {
                let message = format!("import `{name}` is shadowing a builtin");
                found.push_range(&file.place, range, message);
            }
        }
    }
}

type Held = HashMap<(ScopeId, u32), Vec<BindingId>>;

fn attributes(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut chains: Held = HashMap::new();
    let mut names = HashMap::new();
    for (id, binding) in file.semantic.bindings() {
        if file.semantic.scope(binding.written_in).kind != ScopeKind::Class {
            continue;
        }
        let name = file.semantic.name(binding.name);
        if !shadows(file, name) {
            continue;
        }
        let next = u32::try_from(names.len()).unwrap_or(u32::MAX);
        let key = (binding.written_in, *names.entry(name).or_insert(next));
        let chain = chains.entry(key).or_default();
        if binding.kind != BindingKind::Declaration || chain.is_empty() {
            chain.push(id);
        }
    }
    if chains.is_empty() {
        return;
    }
    let mut own: HashMap<BindingId, Vec<TextRange>> = HashMap::new();
    let globals = class_globals(file, &names);
    let linear = binding_facts::linear(file);
    for ((_, reference), target) in file.semantic.references().zip(linear.targets()) {
        let name = file.semantic.name(reference.name);
        let Some(key) = names.get(name) else {
            continue;
        };
        let Some(class) = class_seeing(file, reference) else {
            continue;
        };
        let Some(chain) = chains.get(&(class, *key)) else {
            continue;
        };
        let held = match target {
            Target::Binding(binding) if chain.contains(binding) => Some(*binding),
            Target::Binding(_) | Target::Implicit | Target::Builtin | Target::Starred
                if file.semantic.scope(reference.scope).kind == ScopeKind::Annotation =>
            {
                None
            }
            Target::Binding(_)
            | Target::Implicit
            | Target::Builtin
            | Target::Undefined
            | Target::Starred => declaration_before(file, chain, reference.range).or_else(|| {
                let end = globals.get(&(class, *key))?;
                (*end <= reference.range.start)
                    .then(|| chain.first().copied())
                    .flatten()
            }),
        };
        if let Some(held) = held {
            own.entry(held).or_default().push(reference.range);
        }
    }
    for ((class, _), chain) in &chains {
        if !is_override_class(file, *class) {
            report_chain(file, chain, &own, found);
        }
    }
}

fn class_globals(
    file: &FileContext<'_>,
    names: &HashMap<&str, u32>,
) -> HashMap<(ScopeId, u32), usize> {
    let mut found = HashMap::new();
    for declaration in file.semantic.declarations() {
        if declaration.kind == DeclarationKind::Global
            && let Some(key) = names.get(file.semantic.name(declaration.name))
        {
            let end = file.ast.range(declaration.node).end;
            found.entry((declaration.scope, *key)).or_insert(end);
        }
    }
    found
}

fn class_seeing(file: &FileContext<'_>, reference: &Reference) -> Option<ScopeId> {
    let mut scope = reference.scope;
    loop {
        let found = file.semantic.scope(scope);
        match found.kind {
            ScopeKind::Class => return Some(scope),
            ScopeKind::TypeParameters
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias
            | ScopeKind::Annotation
                if reference.kind != ReferenceKind::Delete =>
            {
                scope = found.parent?;
            }
            ScopeKind::Module
            | ScopeKind::Function
            | ScopeKind::Lambda
            | ScopeKind::Comprehension
            | ScopeKind::Generator
            | ScopeKind::Annotation
            | ScopeKind::TypeParameters
            | ScopeKind::TypeVariable
            | ScopeKind::TypeAlias => return None,
        }
    }
}

fn declaration_before(
    file: &FileContext<'_>,
    chain: &[BindingId],
    range: TextRange,
) -> Option<BindingId> {
    let first = *chain.first()?;
    let binding = file.semantic.binding(first);
    if binding.kind != BindingKind::Declaration || binding.place.quoted.is_some() {
        return None;
    }
    let statement = file.ast.enclosing_statement(binding.place.node)?;
    (file.ast.range(statement).end <= range.start).then_some(first)
}

fn is_override_class(file: &FileContext<'_>, class: ScopeId) -> bool {
    let node = file.semantic.scope(class).place.node;
    decorators(file.ast, node)
        .iter()
        .any(|decorator| binding_facts::is_typing(file, *decorator, "override"))
}

fn report_chain(
    file: &FileContext<'_>,
    chain: &[BindingId],
    own: &HashMap<BindingId, Vec<TextRange>>,
    found: &mut Diagnostics,
) {
    let mut seen: Vec<TextRange> = Vec::new();
    for id in chain {
        let binding = file.semantic.binding(*id);
        if binding.kind.unbinds() {
            seen.clear();
            continue;
        }
        seen.extend(own.get(id).into_iter().flatten());
        let is_attribute = matches!(
            binding.kind,
            BindingKind::Function
                | BindingKind::Assignment
                | BindingKind::AnnotatedAssignment
                | BindingKind::AugmentedAssignment
                | BindingKind::Declaration
                | BindingKind::MatchCapture
                | BindingKind::TypeAlias
        );
        if !is_attribute {
            continue;
        }
        let name = file.semantic.name(binding.name);
        for range in &seen {
            let message = format!("builtin `{name}` is shadowed by a class attribute");
            found.push_range(&file.place, *range, message);
        }
    }
}
