use std::borrow::Cow;

use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use crate::diagnostic::Diagnostics;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

mod tables;

pub(super) const DEPRECATED_IMPORT: Rule = Rule {
    name: "deprecated-import",
    summary: "an import from a deprecated location",
    advice: "import from the current module",
    origin: Origin::Ruff("UP035"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for import in ast.of_kind(NodeType::ImportFrom) {
        let NodeKind::Stmt(Stmt::ImportFrom {
            module: Some(module),
            names,
            level,
        }) = ast.kind(import)
        else {
            continue;
        };
        if level.is_some_and(|level| level > 0) {
            continue;
        }
        let module = ast.identifier(*module);
        if !tables::is_relevant(&module) {
            continue;
        }
        let names = member_names(file, ast.list(*names));
        if names.first().is_some_and(|name| *name == "*") {
            continue;
        }
        report(file, (import, &module, &names), found);
    }
}

fn member_names<'file>(file: &FileContext<'file>, aliases: &[NodeId]) -> Vec<Cow<'file, str>> {
    let ast = file.ast;
    aliases
        .iter()
        .filter_map(|alias| {
            let NodeKind::Alias(alias) = ast.kind(*alias) else {
                return None;
            };
            Some(ast.identifier(alias.name))
        })
        .collect()
}

fn report(
    file: &FileContext<'_>,
    (import, module, names): (NodeId, &str, &[Cow<'_, str>]),
    found: &mut Diagnostics,
) {
    for group in tables::GROUPS.iter().filter(|group| group.from == module) {
        let matched: Vec<String> = names
            .iter()
            .filter(|name| is_listed(file, group, name))
            .map(|name| format!("`{name}`"))
            .collect();
        if !matched.is_empty() {
            let message = format!("import from `{}` instead: {}", group.to, matched.join(", "));
            found.push(file, import, message);
        }
    }
    if module == "typing" && target_version::targets(file, 9) {
        for name in names {
            let renamed = tables::RENAMED
                .iter()
                .find(|(member, _)| *member == &**name);
            if let Some((member, target)) = renamed {
                let message = format!("`typing.{member}` is deprecated, use `{target}` instead");
                found.push(file, import, message);
            }
        }
    }
}

fn is_listed(file: &FileContext<'_>, group: &tables::Group, name: &str) -> bool {
    group.lists.iter().any(|list| {
        list.since
            .is_none_or(|minor| target_version::targets(file, minor))
            && list
                .until
                .is_none_or(|minor| !target_version::targets(file, minor))
            && list.names.contains(&name)
    })
}
