use seedbed_python::{Comprehension, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::called_names;
use crate::ruff::pylint_refactor::names;
use crate::ruff::trees::{self, Tree};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNNECESSARY_DICT_INDEX_LOOKUP: Rule = Rule {
    name: "unnecessary-dict-index-lookup",
    summary: "a dict looked up by key while iterating over its items",
    advice: "use the value of the loop",
    origin: Origin::Ruff("PLR1733"),
    exempt_roles: &[],
    check: Check::File(check_unnecessary_dict_index_lookup),
};

pub(super) const UNNECESSARY_LIST_INDEX_LOOKUP: Rule = Rule {
    name: "unnecessary-list-index-lookup",
    summary: "a sequence indexed while enumerating it",
    advice: "use the value of the loop",
    origin: Origin::Ruff("PLR1736"),
    exempt_roles: &[],
    check: Check::File(check_unnecessary_list_index_lookup),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Dict,
    Sequence,
}

#[derive(Clone, Copy)]
struct Lookup {
    source: Source,
    imports: names::Imports,
}

struct Looped<'ast> {
    sequence: std::borrow::Cow<'ast, str>,
    index: std::borrow::Cow<'ast, str>,
    value: std::borrow::Cow<'ast, str>,
}

fn check_unnecessary_dict_index_lookup(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_lookups(file, Source::Dict, found);
}

fn check_unnecessary_list_index_lookup(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_lookups(file, Source::Sequence, found);
}

fn check_lookups(file: &FileContext<'_>, source: Source, found: &mut Diagnostics) {
    let wanted = match source {
        Source::Dict => "items",
        Source::Sequence => "enumerate",
    };
    if !file.ast.source().contains(wanted) {
        return;
    }
    let lookup = Lookup {
        source,
        imports: names::Imports::of(file),
    };
    for node in file.ast.of_kinds(&[NodeType::For, NodeType::AsyncFor]) {
        check_loop(file, lookup, node, found);
    }
    let kinds = [
        NodeType::ListComp,
        NodeType::SetComp,
        NodeType::DictComp,
        NodeType::GeneratorExp,
    ];
    for tree in trees::with_quoted(file) {
        for node in tree.ast.of_kinds(&kinds) {
            check_comprehension(file, lookup, (tree, node), found);
        }
    }
}

fn check_loop(file: &FileContext<'_>, lookup: Lookup, node: NodeId, found: &mut Diagnostics) {
    let source = lookup.source;
    let ast = file.ast;
    let NodeKind::Stmt(
        Stmt::For {
            target,
            iter,
            body,
            orelse,
            ..
        }
        | Stmt::AsyncFor {
            target,
            iter,
            body,
            orelse,
            ..
        },
    ) = ast.kind(node)
    else {
        return;
    };
    let tree = trees::with_quoted(file).next();
    let Some(looped) = tree.and_then(|tree| looped(file, lookup, tree, (*iter, *target))) else {
        return;
    };
    let mut roots = ast.list(*body).to_vec();
    if source == Source::Sequence {
        roots.extend_from_slice(ast.list(*orelse));
    }
    for access in accesses(ast, roots, &looped) {
        found.push(file, access, message(source));
    }
}

fn check_comprehension(
    file: &FileContext<'_>,
    lookup: Lookup,
    (tree, node): (Tree<'_>, NodeId),
    found: &mut Diagnostics,
) {
    let source = lookup.source;
    let ast = tree.ast;
    let NodeKind::Expr(
        Expr::ListComp { elt, generators }
        | Expr::SetComp { elt, generators }
        | Expr::GeneratorExp { elt, generators }
        | Expr::DictComp {
            value: elt,
            generators,
            ..
        },
    ) = ast.kind(node)
    else {
        return;
    };
    for generator in ast.list(*generators) {
        let NodeKind::Comprehension(Comprehension {
            target, iter, ifs, ..
        }) = ast.kind(*generator)
        else {
            continue;
        };
        let Some(looped) = looped(file, lookup, tree, (*iter, *target)) else {
            match source {
                Source::Dict => continue,
                Source::Sequence => return,
            }
        };
        let mut roots = vec![*elt];
        if source == Source::Dict {
            roots.extend_from_slice(ast.list(*ifs));
        }
        for access in accesses(ast, roots, &looped) {
            found.push_range(&file.place, tree.range(access), message(source));
        }
    }
}

fn message(source: Source) -> String {
    match source {
        Source::Dict => "unnecessary lookup of a dict value by its key".to_owned(),
        Source::Sequence => "unnecessary lookup of a list item by its index".to_owned(),
    }
}

fn name(ast: &Ast, node: NodeId) -> Option<std::borrow::Cow<'_, str>> {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) else {
        return None;
    };
    Some(ast.identifier(*id))
}

fn looped<'tree>(
    file: &FileContext<'_>,
    lookup: Lookup,
    tree: Tree<'tree>,
    (iter, target): (NodeId, NodeId),
) -> Option<Looped<'tree>> {
    let ast = tree.ast;
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(iter)
    else {
        return None;
    };
    let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(target) else {
        return None;
    };
    let [index, value] = ast.list(*elts) else {
        return None;
    };
    let (index, value) = (name(ast, *index)?, name(ast, *value)?);
    if index == "_" || value == "_" {
        return None;
    }
    let sequence = match lookup.source {
        Source::Dict => {
            let NodeKind::Expr(Expr::Attribute {
                value: dict, attr, ..
            }) = ast.kind(*func)
            else {
                return None;
            };
            if args.len != 0 || keywords.len != 0 || ast.identifier(*attr) != "items" {
                return None;
            }
            name(ast, *dict)?
        }
        Source::Sequence => {
            let sequence = name(ast, *ast.list(*args).first()?)?;
            if !starts_at_zero(ast, ast.list(*args), ast.list(*keywords))
                || !lookup.imports.may_be_builtin(ast, *func, &["enumerate"])
                || called_names::builtin(file, tree.place(*func)).as_deref() != Some("enumerate")
            {
                return None;
            }
            sequence
        }
    };
    Some(Looped {
        sequence,
        index,
        value,
    })
}

fn starts_at_zero(ast: &Ast, args: &[NodeId], keywords: &[NodeId]) -> bool {
    let named = keywords.iter().find_map(|keyword| {
        let NodeKind::Keyword(keyword) = ast.kind(*keyword) else {
            return None;
        };
        let arg = keyword.arg?;
        (ast.identifier(arg) == "start").then_some(keyword.value)
    });
    named.or_else(|| args.get(1).copied()).is_none_or(|start| {
        matches!(
            ast.constant(start),
            Some(Constant::Integer(number)) if number.small() == Some(0)
        )
    })
}

fn accesses(ast: &Ast, roots: Vec<NodeId>, looped: &Looped<'_>) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = roots;
    waiting.reverse();
    while let Some(node) = waiting.pop() {
        if let Some((targets, value)) = assignment(ast, node) {
            if targets
                .iter()
                .any(|target| is_changed(ast, *target, looped))
            {
                break;
            }
            waiting.extend(value);
            continue;
        }
        if is_access(ast, ast.kind(node), looped) {
            found.push(node);
        }
        let first = waiting.len();
        waiting.extend(ast.children(node));
        waiting[first..].sort_by_key(|child| std::cmp::Reverse(ast.range(*child).start));
    }
    found
}

fn assignment(ast: &Ast, node: NodeId) -> Option<(&[NodeId], Option<NodeId>)> {
    let NodeKind::Stmt(statement) = ast.kind(node) else {
        return None;
    };
    if let Stmt::Assign { targets, value, .. } = statement {
        return Some((ast.list(*targets), Some(*value)));
    }
    if let Stmt::AugAssign { target, value, .. } = statement {
        return Some((std::slice::from_ref(target), Some(*value)));
    }
    if let Stmt::AnnAssign { target, value, .. } = statement {
        let target = value.map(|_| std::slice::from_ref(target));
        return Some((target.unwrap_or_default(), *value));
    }
    if let Stmt::Delete { targets } = statement {
        return Some((ast.list(*targets), None));
    }
    None
}

fn is_access(ast: &Ast, kind: &NodeKind, looped: &Looped<'_>) -> bool {
    let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind else {
        return false;
    };
    name(ast, *value).is_some_and(|value| value == looped.sequence)
        && name(ast, *slice).is_some_and(|slice| slice == looped.index)
}

fn is_changed(ast: &Ast, target: NodeId, looped: &Looped<'_>) -> bool {
    name(ast, target).map_or_else(
        || is_access(ast, ast.kind(target), looped),
        |id| id == looped.sequence || id == looped.index || id == looped.value,
    )
}
