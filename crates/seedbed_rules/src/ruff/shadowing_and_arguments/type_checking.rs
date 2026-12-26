use std::collections::HashSet;

use seedbed_python::{Expr, NodeId, NodeKind, Operator, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{BindingId, BindingKind, Place, QuotedId, ScopeKind, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts::{self, Flavor};
use crate::ruff::target_version::is_stub;
use crate::ruff::type_checking;
use crate::ruff::typing_context::TypingContext;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const RUNTIME_IMPORT_IN_TYPE_CHECKING_BLOCK: Rule = Rule {
    name: "runtime-import-in-type-checking-block",
    summary: "an import under TYPE_CHECKING that is used at runtime",
    advice: "move the import out of the block, or quote the uses",
    origin: Origin::Ruff("TC004"),
    exempt_roles: &[],
    check: Check::File(runtime_imports),
};

pub(super) const EMPTY_TYPE_CHECKING_BLOCK: Rule = Rule {
    name: "empty-type-checking-block",
    summary: "a TYPE_CHECKING block that only passes",
    advice: "delete the block",
    origin: Origin::Ruff("TC005"),
    exempt_roles: &[],
    check: Check::File(empty_blocks),
};

pub(super) const RUNTIME_CAST_VALUE: Rule = Rule {
    name: "runtime-cast-value",
    summary: "an unquoted type in typing.cast()",
    advice: "quote the type so it is not evaluated at runtime",
    origin: Origin::Ruff("TC006"),
    exempt_roles: &[],
    check: Check::File(cast_values),
};

pub(super) const RUNTIME_STRING_UNION: Rule = Rule {
    name: "runtime-string-union",
    summary: "a string in an X | Y union that is evaluated at runtime",
    advice: "quote the whole union",
    origin: Origin::Ruff("TC010"),
    exempt_roles: &[],
    check: Check::File(string_unions),
};

fn runtime_imports(file: &FileContext<'_>, found: &mut Diagnostics) {
    if is_stub(file) {
        return;
    }
    let candidates = typing_imports(file);
    if candidates.is_empty() {
        return;
    }
    let used = used_at_runtime(file);
    let linear = binding_facts::linear(file);
    for id in candidates {
        let mut next = Some(id);
        let is_used = std::iter::from_fn(|| {
            let current = next?;
            next = linear
                .previous(current)
                .filter(|before| !file.semantic.binding(*before).kind.unbinds());
            Some(current)
        })
        .any(|held| used.contains(&held));
        let binding = file.semantic.binding(id);
        if let Some(path) = binding_facts::imported_path(file, binding).filter(|_| is_used) {
            let message = format!("`{path}` is imported for type checking and used at runtime");
            found.push_range(&file.place, binding.range, message);
        }
    }
}

fn typing_imports(file: &FileContext<'_>) -> Vec<BindingId> {
    let finals = binding_facts::linear(file).finals().iter();
    finals
        .copied()
        .filter(|id| {
            let binding = file.semantic.binding(*id);
            let scope = file.semantic.scope(binding.written_in).kind;
            matches!(binding.kind, BindingKind::Import(_))
                && matches!(scope, ScopeKind::Module | ScopeKind::Function)
                && binding.place.quoted.is_none()
                && binding_facts::flavor(file, binding) != Flavor::Future
                && type_checking::is_inside(file, binding.place.node)
        })
        .collect()
}

fn used_at_runtime(file: &FileContext<'_>) -> HashSet<BindingId> {
    let linear = binding_facts::linear(file);
    let typing = TypingContext::new(file);
    let mut used = HashSet::new();
    for ((_, reference), target) in file.semantic.references().zip(linear.targets()) {
        let Target::Binding(binding) = target else {
            continue;
        };
        let is_import = matches!(file.semantic.binding(*binding).kind, BindingKind::Import(_));
        if is_import
            && reference.place.quoted.is_none()
            && !used.contains(binding)
            && !typing.holds(file, reference.place.node)
        {
            used.insert(*binding);
        }
    }
    let module = file.semantic.module_scope();
    if file.semantic.symbol_named(module, "__getattr__").is_none() {
        used.extend(
            linear
                .exported()
                .iter()
                .filter_map(|export| match export.target {
                    Target::Binding(binding) => Some(binding),
                    Target::Implicit | Target::Builtin | Target::Undefined | Target::Starred => {
                        None
                    }
                }),
        );
    }
    used
}

fn empty_blocks(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kind(NodeType::If) {
        let NodeKind::Stmt(Stmt::If { body, orelse, .. }) = file.ast.kind(node) else {
            continue;
        };
        let body = file.ast.list(*body);
        let [only] = body else {
            continue;
        };
        if matches!(file.ast.kind(*only), NodeKind::Stmt(Stmt::Pass))
            && orelse.len == 0
            && type_checking::is_guard(file, node)
        {
            found.push(file, *only, "empty type-checking block".to_owned());
        }
    }
}

fn cast_values(file: &FileContext<'_>, found: &mut Diagnostics) {
    if is_stub(file) {
        return;
    }
    for call in file.ast.of_kind(NodeType::Call) {
        check_cast(file, (file.ast, None, call), found);
    }
    for (id, quoted) in file.semantic.quoted() {
        let ast = quoted.annotation.ast();
        for call in ast.of_kind(NodeType::Call) {
            check_cast(file, (ast, Some(id), call), found);
        }
    }
}

fn check_cast(
    file: &FileContext<'_>,
    (ast, quoted, call): (&Ast, Option<QuotedId>, NodeId),
    found: &mut Diagnostics,
) {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(call)
    else {
        return;
    };
    if args.len == 0 && keywords.len == 0 {
        return;
    }
    let is_cast = |name: &seedbed_python_semantic::QualifiedName| {
        name.is("typing.cast") || name.is("typing_extensions.cast")
    };
    let is_called = match quoted {
        None => file.semantic.callee(ast, call).is_some_and(is_cast),
        Some(_) => file
            .semantic
            .qualified_name(
                ast,
                Place {
                    quoted,
                    node: *func,
                },
            )
            .is_some_and(|name| is_cast(&name)),
    };
    if !is_called {
        return;
    }
    let range = |node: NodeId| match quoted {
        Some(quoted) => file.semantic.reported_range(quoted, node),
        None => ast.range(node),
    };
    let keywords = ast.list(*keywords);
    let first_keyword = keywords.first().map(|first| ast.range(*first).start);
    let positional = ast
        .list(*args)
        .first()
        .copied()
        .filter(|first| first_keyword.is_none_or(|start| ast.range(*first).start < start));
    let named = keywords.iter().filter_map(|keyword| {
        let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
            return None;
        };
        let is_type = keyword.arg.is_some_and(|arg| ast.identifier(arg) == "typ");
        is_type.then_some(keyword.value)
    });
    for value in positional.into_iter().chain(named) {
        if !matches!(ast.constant(value), Some(Constant::Text(_))) {
            let mut reported = range(value);
            let shares_parentheses =
                matches!(ast.kind(value), NodeKind::Expr(Expr::GeneratorExp { .. }))
                    && ast.range(value).end == ast.range(call).end;
            if shares_parentheses {
                reported.start += 1;
            }
            report_range(file, reported, "quote the type in typing.cast()", found);
        }
    }
}

fn report_range(file: &FileContext<'_>, range: TextRange, message: &str, found: &mut Diagnostics) {
    found.push_range(&file.place, range, message.to_owned());
}

fn string_unions(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut typing = None;
    let mut types = None;
    for node in file.ast.of_kind(NodeType::BinOp) {
        if !is_bit_or(file.ast, node) || is_nested_union(file, node) {
            continue;
        }
        let leaves = text_leaves(file.ast, node);
        if leaves.is_empty() {
            continue;
        }
        let types = types.get_or_insert_with(|| type_strings(file));
        let is_type =
            leaves.iter().any(|leaf| types.contains(&leaf.0)) || is_annotation(file, node);
        let typing = typing.get_or_insert_with(|| TypingContext::new(file));
        if !is_type || typing.holds(file, node) {
            continue;
        }
        for leaf in leaves {
            found.push(
                file,
                leaf,
                "invalid string member in a union type".to_owned(),
            );
        }
    }
}

fn type_strings(file: &FileContext<'_>) -> HashSet<u32> {
    let quoted = file.semantic.quoted().map(|(_, quoted)| quoted.place);
    let unparsed = file.semantic.unparsed().map(|unparsed| unparsed.place);
    quoted
        .chain(unparsed)
        .filter(|place| place.quoted.is_none())
        .map(|place| place.node.0)
        .collect()
}

fn is_bit_or(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::BinOp {
            op: Operator::BitOr,
            ..
        })
    )
}

fn text_leaves(ast: &Ast, union: NodeId) -> Vec<NodeId> {
    let mut leaves = Vec::new();
    let mut waiting = vec![union];
    while let Some(node) = waiting.pop() {
        match ast.kind(node) {
            NodeKind::Expr(Expr::BinOp {
                left,
                right,
                op: Operator::BitOr,
            }) => waiting.extend([*right, *left]),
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
            | NodeKind::TypeParam(_) => {
                let is_text = matches!(
                    ast.constant(node),
                    Some(Constant::Text(_) | Constant::Bytes(_))
                );
                leaves.extend(is_text.then_some(node));
            }
        }
    }
    leaves
}

fn is_nested_union(file: &FileContext<'_>, node: NodeId) -> bool {
    let Some(mut parent) = file.ast.parent(node) else {
        return false;
    };
    if matches!(file.ast.kind(parent), NodeKind::Expr(Expr::Tuple { .. })) {
        let Some(outer) = file.ast.parent(parent) else {
            return false;
        };
        parent = outer;
    } else if is_bit_or(file.ast, parent) {
        return true;
    }
    matches!(
        file.ast.kind(parent),
        NodeKind::Expr(Expr::Subscript { value, .. })
            if binding_facts::is_typing(file, *value, "Union")
    )
}

fn is_annotation(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let mut child = node;
    let mut below = node;
    while let Some(parent) = ast.parent(child) {
        match ast.kind(parent) {
            NodeKind::Expr(Expr::BinOp { .. } | Expr::Tuple { .. }) => {}
            NodeKind::Expr(Expr::Subscript { value, slice, .. }) if slice.0 == child.0 => {
                let is_metadata = binding_facts::is_typing(file, *value, "Annotated")
                    && ast
                        .children(child)
                        .next()
                        .is_some_and(|first| first.0 != below.0);
                if is_metadata {
                    return false;
                }
            }
            NodeKind::Stmt(Stmt::AnnAssign { annotation, .. }) => return annotation.0 == child.0,
            NodeKind::Stmt(
                Stmt::FunctionDef { returns, .. } | Stmt::AsyncFunctionDef { returns, .. },
            ) => return returns.is_some_and(|returns| returns.0 == child.0),
            NodeKind::Arg(arg) => return arg.annotation.is_some_and(|found| found.0 == child.0),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => return false,
        }
        below = child;
        child = parent;
    }
    false
}
