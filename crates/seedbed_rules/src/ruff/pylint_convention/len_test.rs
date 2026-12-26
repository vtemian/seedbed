use seedbed_python::{Expr, NodeId, NodeKind, Stmt, UnaryOperator};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::{Binding, BindingKind, QualifiedName, Resolution, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
use crate::ruff::call_arguments;
use crate::ruff::python_type::{self, PythonType, Resolved};
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::ruff::typed_bindings;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const LEN_TEST: Rule = Rule {
    name: "len-test",
    summary: "len of a sequence used as a condition",
    advice: "test the sequence itself",
    origin: Origin::Ruff("PLC1802"),
    exempt_roles: &[],
    check: Check::File(check),
};

const SEQUENCE_CONSTRUCTORS: [&str; 23] = [
    "ascii",
    "bin",
    "bytearray",
    "bytes",
    "chr",
    "dict",
    "dir",
    "format",
    "frozenset",
    "globals",
    "hex",
    "input",
    "list",
    "locals",
    "memoryview",
    "oct",
    "range",
    "repr",
    "set",
    "sorted",
    "str",
    "tuple",
    "vars",
];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(argument) = measured(file, site) else {
            continue;
        };
        if is_sequence(file, site, argument) || names_a_sequence(file, site, argument) {
            let written = site.ast.text(site.ast.range(argument));
            let message = format!("len({written}) used as a condition without comparison");
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn measured(file: &FileContext<'_>, site: Site<'_>) -> Option<NodeId> {
    let call = call_arguments::call(site.ast, site.node)?;
    let ([argument], []) = (call.args, call.keywords) else {
        return None;
    };
    let is_named = matches!(
        site.ast.kind(call.func),
        NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
    );
    let is_tested = is_named
        && is_in_boolean_test(file, site)
        && star_builtins::name_at(file, site, call.func)
            .is_some_and(|name| name.is("builtins.len"));
    is_tested.then_some(*argument)
}

fn is_in_boolean_test(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let ast = site.ast;
    let mut child = site.node;
    while let Some(parent) = ast.parent(child) {
        let kind = ast.kind(parent);
        if let NodeKind::Expr(Expr::UnaryOp {
            op: UnaryOperator::Not,
            ..
        }) = kind
        {
            return true;
        }
        if !matches!(kind, NodeKind::Expr(Expr::BoolOp { .. })) {
            return is_test_of(file, site, (parent, child));
        }
        child = parent;
    }
    false
}

fn is_test_of(file: &FileContext<'_>, site: Site<'_>, (parent, child): (NodeId, NodeId)) -> bool {
    let ast = site.ast;
    let field = ast.field(child);
    let kind = ast.kind(parent);
    if let NodeKind::Expr(Expr::Call { func, args, .. }) = kind {
        return ast
            .list(*args)
            .first()
            .is_some_and(|first| first.0 == child.0)
            && star_builtins::name_at(file, site, *func)
                .is_some_and(|name| name.is("builtins.bool"));
    }
    if matches!(kind, NodeKind::Comprehension(_)) {
        return field == Some(Field::Ifs);
    }
    if matches!(kind, NodeKind::MatchCase(_)) {
        return field == Some(Field::Guard);
    }
    let is_tested = matches!(
        kind,
        NodeKind::Stmt(Stmt::If { .. } | Stmt::While { .. } | Stmt::Assert { .. })
            | NodeKind::Expr(Expr::IfExp { .. })
    );
    is_tested && field == Some(Field::Test)
}

fn is_sequence(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Call { func, .. }) = site.ast.kind(node) {
        return is_constructor(star_builtins::name_at(file, site, *func));
    }
    is_sequence_display(site.ast, node)
}

fn is_assigned_sequence(file: &FileContext<'_>, value: NodeId) -> bool {
    if let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(value) {
        return is_constructor(star_builtins::qualified_name(file, *func));
    }
    is_sequence_display(file.ast, value)
}

fn is_constructor(name: Option<QualifiedName>) -> bool {
    name.is_some_and(|name| {
        name.path
            .strip_prefix("builtins.")
            .is_some_and(|name| SEQUENCE_CONSTRUCTORS.contains(&name))
    })
}

fn is_sequence_display(ast: &Ast, node: NodeId) -> bool {
    matches!(
        python_type::of(ast, node),
        Resolved::Atom(
            PythonType::Dict
                | PythonType::List
                | PythonType::Set
                | PythonType::Tuple
                | PythonType::String
                | PythonType::Bytes
        )
    )
}

fn names_a_sequence(file: &FileContext<'_>, site: Site<'_>, name: NodeId) -> bool {
    if !matches!(site.ast.kind(name), NodeKind::Expr(Expr::Name { .. })) {
        return false;
    }
    let Some(binding) = current_binding(file, site, name) else {
        return false;
    };
    match typed_bindings::value_of(file, binding) {
        Some(value) => is_assigned_sequence(file, value),
        None => binding.kind == BindingKind::Parameter && is_variadic(file, binding.place.node),
    }
}

fn current_binding<'file>(
    file: &FileContext<'file>,
    site: Site<'_>,
    name: NodeId,
) -> Option<&'file Binding> {
    let semantic = file.semantic;
    let reference_id = semantic.reference_at(site.place(name))?;
    let reference = semantic.reference(reference_id);
    let scope = semantic.scope_of(site.place(site.node))?;
    let Resolution::Symbol(symbol) = reference.resolution else {
        return None;
    };
    let latest = semantic
        .symbol(symbol)
        .bindings
        .iter()
        .map(|id| semantic.binding(*id))
        .rfind(|binding| {
            binding.written_in == scope
                && binding.kind != BindingKind::Declaration
                && binding.range.start < reference.range.start
        })?;
    if latest.kind != BindingKind::Deletion {
        return Some(latest);
    }
    let Target::Binding(kept) = binding_facts::linear(file).target(reference_id) else {
        return None;
    };
    Some(semantic.binding(kept)).filter(|binding| binding.written_in == scope)
}

fn is_variadic(file: &FileContext<'_>, parameter: NodeId) -> bool {
    matches!(
        file.ast.field(parameter),
        Some(Field::Vararg | Field::Kwarg)
    ) && file
        .ast
        .parent(parameter)
        .and_then(|arguments| file.ast.parent(arguments))
        .is_some_and(|owner| {
            matches!(
                file.ast.kind(owner),
                NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
            )
        })
}
