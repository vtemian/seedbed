use std::collections::HashMap;

use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::ruff::seen_name::When;
use crate::ruff::sites::Site;
use crate::ruff::{binding_facts, typing_places};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Moment {
    turn: usize,
    start: usize,
}

pub(super) fn is_seen(file: &FileContext<'_>, site: Site<'_>, module: &str) -> bool {
    is_seen_when(file, (site.place(site.node), When::Read), module)
}

pub(super) fn is_seen_when(
    file: &FileContext<'_>,
    (place, when): (Place, When),
    module: &str,
) -> bool {
    let modules = file.shared.modules.get_or_init(|| modules(file));
    let Some(first) = modules.get(module) else {
        return false;
    };
    let now = match when {
        When::Read => moment(file, place),
        When::Before(from) => moment(file, from),
        When::After(statement) => Moment {
            start: file.ast.range(statement).end,
            ..moment(file, Place::file(statement))
        },
        When::End => return true,
    };
    *first < now
}

fn moment(file: &FileContext<'_>, place: Place) -> Moment {
    Moment {
        turn: binding_facts::linear(file).turn((file.semantic, file.ast), place),
        start: typing_places::range(file, place).start,
    }
}

fn modules(file: &FileContext<'_>) -> HashMap<String, Moment> {
    let mut modules = HashMap::new();
    for import in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        let now = moment(file, Place::file(import));
        for module in imported(file, import) {
            let first = modules.entry(module).or_insert(now);
            *first = now.min(*first);
        }
    }
    modules
}

fn imported(file: &FileContext<'_>, import: NodeId) -> Vec<String> {
    let ast = file.ast;
    let outermost = |path: &str| path.split('.').next().unwrap_or(path).to_owned();
    if let NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(name),
        level,
        ..
    }) = ast.kind(import)
        && level.unwrap_or_default() == 0
    {
        return vec![outermost(&ast.identifier(*name))];
    }
    let NodeKind::Stmt(Stmt::Import { names }) = ast.kind(import) else {
        return Vec::new();
    };
    let names = ast.list(*names).iter();
    names
        .filter_map(|alias| {
            let NodeKind::Alias(alias) = ast.kind(*alias) else {
                return None;
            };
            Some(outermost(&ast.identifier(alias.name)))
        })
        .collect()
}
