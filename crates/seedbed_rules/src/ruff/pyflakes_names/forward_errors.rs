use std::collections::{HashMap, HashSet};

use seedbed_python::{NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{DeclarationKind, NameId, ScopeId};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::pyflakes_statements::function_only::{self, Keyword};
use crate::ruff::pylint_calls::async_context;
use crate::ruff::trees::{self, Tree};
use crate::run::FileContext;

const COMPREHENSIONS: [NodeType; 3] = [NodeType::ListComp, NodeType::SetComp, NodeType::DictComp];

pub(super) fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut quoted = trees::with_quoted(file).skip(1).peekable();
    if quoted.peek().is_none() {
        return;
    }
    let globals = globals(file);
    for tree in quoted {
        let mut report = |node: NodeId, message: &str| {
            found.push_range(&file.place, tree.range(node), message.to_owned());
        };
        check_functions(file, tree, &mut report);
        check_comprehensions(file, tree, &mut report);
        check_keywords(tree, &mut report);
        if !globals.is_empty() {
            check_globals(file, tree, &globals, &mut report);
        }
    }
}

fn check_functions(file: &FileContext<'_>, tree: Tree<'_>, report: &mut impl FnMut(NodeId, &str)) {
    for (kind, keyword) in [
        (NodeType::Yield, Keyword::Yield),
        (NodeType::YieldFrom, Keyword::YieldFrom),
        (NodeType::Await, Keyword::Await),
    ] {
        for node in tree.ast.of_kind(kind) {
            let place = tree.place(node);
            if !function_only::is_allowed(file, place, keyword) {
                report(
                    node,
                    "yield or await outside of a function in an annotation",
                );
            }
            let is_await = matches!(keyword, Keyword::Await);
            if is_await && async_context::is_outside(file, place) {
                report(node, "await outside of an async function in an annotation");
            }
            if matches!(keyword, Keyword::YieldFrom)
                && async_context::is_in_async_function(file, place)
            {
                report(node, "yield from in an async function in an annotation");
            }
        }
    }
}

fn check_comprehensions(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    report: &mut impl FnMut(NodeId, &str),
) {
    for node in tree.ast.of_kinds(&COMPREHENSIONS) {
        for clause in tree.ast.children(node) {
            if let NodeKind::Comprehension(comprehension) = tree.ast.kind(clause)
                && comprehension.is_async != 0
                && async_context::is_outside(file, tree.place(node))
            {
                report(clause, "async comprehension outside of an async function");
            }
        }
    }
}

fn check_keywords(tree: Tree<'_>, report: &mut impl FnMut(NodeId, &str)) {
    for node in tree.ast.of_kind(NodeType::Call) {
        let keywords = call_arguments::call(tree.ast, node).map_or(&[][..], |call| call.keywords);
        let mut seen = HashSet::new();
        for keyword in keywords {
            if let Some((Some(name), _)) = call_arguments::keyword_parts(tree.ast, *keyword)
                && !seen.insert(tree.ast.identifier(name))
            {
                report(*keyword, "keyword argument repeated in an annotation");
            }
        }
    }
}

fn globals(file: &FileContext<'_>) -> HashMap<(ScopeId, NameId), usize> {
    let mut found = HashMap::new();
    for declaration in file.semantic.declarations() {
        if declaration.kind == DeclarationKind::Global {
            let start = file.ast.range(declaration.node).start;
            let last = found
                .entry((declaration.scope, declaration.name))
                .or_insert(start);
            *last = start.max(*last);
        }
    }
    found
}

fn check_globals(
    file: &FileContext<'_>,
    tree: Tree<'_>,
    globals: &HashMap<(ScopeId, NameId), usize>,
    report: &mut impl FnMut(NodeId, &str),
) {
    for node in tree.ast.of_kind(NodeType::Name) {
        let place = tree.place(node);
        let Some(reference) = file.semantic.reference_at(place) else {
            continue;
        };
        let name = file.semantic.reference(reference).name;
        let scope = async_context::written_in(file, place);
        let declared = scope.and_then(|scope| globals.get(&(scope, name)));
        if declared.is_some_and(|start| tree.range(node).start < *start) {
            report(
                node,
                "name used before its global declaration in an annotation",
            );
        }
    }
}
