use std::collections::{BTreeMap, BTreeSet};

use seedbed_project::{DefinitionId, Guarded, ProjectIndex, Resolved, Role};
use seedbed_python::{Expr, NodeKind};
use seedbed_python_ast::Position;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

pub(crate) const GUARDED_AWAITS: Rule = Rule {
    name: "guarded-awaits",
    summary: "a function awaits both halves of a pair that must finish together",
    advice: "decorate the function so that a cancellation cannot leave one half done",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Migration],
    check: Check::Project(check),
};

struct Name<'config> {
    configured: &'config str,
    denoted: Vec<String>,
}

type Awaiting<'config> = BTreeMap<DefinitionId, (usize, &'config str)>;

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let mut missing = BTreeSet::new();
    for row in &project.config.guarded {
        check_row(project, row, &mut missing, found);
    }
    for name in missing {
        let message = format!("guarded name `{name}` names nothing in the project");
        let position = Position { line: 0, column: 0 };
        found.push_path("pyproject.toml", position, message);
    }
}

fn check_row<'config>(
    project: &ProjectContext<'_>,
    row: &'config Guarded,
    missing: &mut BTreeSet<&'config str>,
    found: &mut ProjectDiagnostics,
) {
    let index = project.index;
    let first = names(index, &row.first, missing);
    let second = names(index, &row.second, missing);
    let decorator = names(index, std::slice::from_ref(&row.decorator), missing);
    let first = awaiting(project, &first);
    let second = awaiting(project, &second);
    for (id, (_, one)) in &first {
        let Some((_, other)) = second.get(id) else {
            continue;
        };
        let definition = index.definition(*id);
        let is_decorated = definition.decorators.iter().any(|applied| {
            let mut wanted = decorator.iter().flat_map(|name| &name.denoted);
            applied.is_half_read || wanted.any(|name| applied.names.contains(name))
        });
        if is_decorated {
            continue;
        }
        let file = &project.files[definition.file.at()];
        let function = file.ast.function_name(definition.node).unwrap_or_default();
        let message = format!(
            "`{function}` awaits `{one}` and `{other}`; decorate it with `{}`",
            row.decorator
        );
        let subject = file.ast.dotted_name(definition.node).unwrap_or_default();
        found.push_named(file, definition.node, &subject, message);
    }
}

fn names<'config>(
    index: &ProjectIndex,
    configured: &'config [String],
    missing: &mut BTreeSet<&'config str>,
) -> Vec<Name<'config>> {
    let mut found = Vec::new();
    for configured in configured {
        let denoted = match index.resolve(configured) {
            Resolved::Names(denoted) => denoted,
            Resolved::Outside => vec![configured.clone()],
            Resolved::Missing => {
                missing.insert(configured.as_str());
                continue;
            }
        };
        found.push(Name {
            configured,
            denoted,
        });
    }
    found
}

fn awaiting<'config>(project: &ProjectContext<'_>, names: &[Name<'config>]) -> Awaiting<'config> {
    let mut found = Awaiting::new();
    for name in names {
        for site in name.denoted.iter().flat_map(|one| project.index.calls(one)) {
            let Some(function) = site.function else {
                continue;
            };
            let ast = project.files[site.file.at()].ast;
            let is_awaited = ast.parent(site.node).is_some_and(|parent| {
                matches!(ast.kind(parent), NodeKind::Expr(Expr::Await { .. }))
            });
            if !is_awaited {
                continue;
            }
            let at = ast.range(site.node).start;
            let earliest = found.entry(function).or_insert((at, name.configured));
            if at < earliest.0 {
                *earliest = (at, name.configured);
            }
        }
    }
    found
}
