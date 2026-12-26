use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const LOOP_VARIABLE_OVERRIDES_ITERATOR: Rule = Rule {
    name: "loop-variable-overrides-iterator",
    summary: "a loop variable with the name of what the loop iterates",
    advice: "rename the loop variable",
    origin: Origin::Ruff("B020"),
    exempt_roles: &[],
    check: Check::File(check),
};

enum Step {
    Visit(NodeId),
    LeaveLambda(NodeId),
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for statement in file.ast.of_kinds(&[NodeType::For, NodeType::AsyncFor]) {
        let NodeKind::Stmt(Stmt::For { target, iter, .. } | Stmt::AsyncFor { target, iter, .. }) =
            file.ast.kind(statement)
        else {
            continue;
        };
        let iterated = names_in(file, *iter);
        if iterated.is_empty() {
            continue;
        }
        for (name, node) in names_in(file, *target) {
            if iterated.contains_key(&name) {
                let message =
                    format!("loop control variable `{name}` overrides iterable it iterates");
                found.push(file, node, message);
            }
        }
    }
}

fn names_in(file: &FileContext<'_>, root: NodeId) -> HashMap<String, NodeId> {
    let mut found = HashMap::new();
    let mut waiting = vec![Step::Visit(root)];
    while let Some(step) = waiting.pop() {
        match step {
            Step::Visit(node) => visit(file, node, &mut waiting, &mut found),
            Step::LeaveLambda(arguments) => forget(file, arguments, &mut found),
        }
    }
    found
}

fn visit(
    file: &FileContext<'_>,
    node: NodeId,
    waiting: &mut Vec<Step>,
    found: &mut HashMap<String, NodeId>,
) {
    let from = waiting.len();
    let kind = file.ast.kind(node);
    if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        found.insert(file.ast.identifier(*id).into_owned(), node);
    } else if let NodeKind::Expr(
        Expr::ListComp { generators, .. }
        | Expr::SetComp { generators, .. }
        | Expr::GeneratorExp { generators, .. }
        | Expr::DictComp { generators, .. },
    ) = kind
    {
        for generator in file.ast.list(*generators) {
            if let NodeKind::Comprehension(generator) = file.ast.kind(*generator) {
                waiting.push(Step::Visit(generator.iter));
            }
        }
    } else if let NodeKind::Expr(Expr::Lambda { args, body }) = kind {
        waiting.extend(file.ast.children(*body).map(Step::Visit));
        waiting.push(Step::LeaveLambda(*args));
    } else {
        waiting.extend(file.ast.children(node).map(Step::Visit));
    }
    waiting[from..].reverse();
}

fn forget(file: &FileContext<'_>, arguments: NodeId, found: &mut HashMap<String, NodeId>) {
    let NodeKind::Arguments(arguments) = file.ast.kind(arguments) else {
        return;
    };
    let all = [arguments.posonlyargs, arguments.args, arguments.kwonlyargs];
    for parameter in all.into_iter().flat_map(|list| file.ast.list(list)) {
        if let NodeKind::Arg(parameter) = file.ast.kind(*parameter) {
            found.remove(&*file.ast.identifier(parameter.arg));
        }
    }
}
