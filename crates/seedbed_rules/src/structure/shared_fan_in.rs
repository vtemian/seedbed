use std::collections::{BTreeSet, HashMap, HashSet};

use seedbed_project::{Config, FileId, ModuleId, Role};
use seedbed_python::TextRange;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::ProjectContext;

const GROUPS: [&str; 2] = ["apps", "features"];
const PACKAGE_FILES: [&str; 2] = ["__init__.py", "__init__.pyi"];

pub(crate) const SHARED_FAN_IN: Rule = Rule {
    name: "shared-fan-in",
    summary: "a shared module that only one owner imports",
    advice: "a shared folder holds what two owners share; move a module with one owner into that owner",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Owner<'path> {
    Shared,
    Folder(&'path str),
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let index = project.index;
    let ambiguous = ambiguous_modules(project);
    for ((id, file), context) in index.files().zip(&project.files) {
        if !is_shared_module(project.config, &file.path) || ambiguous.contains(&file.module) {
            continue;
        }
        let owners = owners_of(project, id);
        let mut owners = owners.into_iter();
        let (Some(Owner::Folder(owner)), None) = (owners.next(), owners.next()) else {
            continue;
        };
        let module = index.graph().name(file.module);
        let message = format!("{module} is imported only by {owner}; move it into {owner}");
        found.push_range(&context.place, TextRange { start: 0, end: 0 }, message);
    }
}

fn is_shared(config: &Config, path: &str) -> bool {
    config.owners.shared.iter().any(|entry| entry.covers(path))
}

fn is_shared_module(config: &Config, path: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or(path);
    is_shared(config, path) && !PACKAGE_FILES.contains(&name)
}

fn ambiguous_modules(project: &ProjectContext<'_>) -> HashSet<ModuleId> {
    let mut stems: HashMap<ModuleId, &str> = HashMap::new();
    let mut found = HashSet::new();
    for (_, file) in project.index.files() {
        let stem = file
            .path
            .rsplit_once('.')
            .map_or(file.path.as_str(), |(stem, _)| stem);
        if *stems.entry(file.module).or_insert(stem) != stem {
            found.insert(file.module);
        }
    }
    found
}

fn owners_of<'run>(project: &ProjectContext<'run>, shared: FileId) -> BTreeSet<Owner<'run>> {
    let index = project.index;
    let module = index.file(shared).module;
    let importers = index.graph().importers(module);
    importers
        .filter_map(|edge| {
            let reader = index.file(edge.file);
            if reader.module == module {
                return None;
            }
            let owner = owner_of(project.config, &reader.path);
            let is_shared_test = owner == Owner::Shared && reader.role == Role::Test;
            (!is_shared_test).then_some(owner)
        })
        .collect()
}

fn owner_of<'path>(config: &Config, path: &'path str) -> Owner<'path> {
    if is_shared(config, path) {
        return Owner::Shared;
    }
    let roots = config.source.iter();
    let Some(root) = roots
        .filter_map(|entry| entry.deepest_named_depth(path))
        .max()
    else {
        return Owner::Folder(first_folders(path, 1));
    };
    let parts: Vec<&str> = path.split('/').collect();
    let is_group = |at: usize| parts.get(at).is_some_and(|part| GROUPS.contains(part));
    let rooted_in_group = root.checked_sub(1).is_some_and(is_group);
    let is_grouped = !rooted_in_group && is_group(root) && parts.len() > root + 2;
    let depth = root + if is_grouped { 2 } else { 1 };
    Owner::Folder(first_folders(path, depth))
}

fn first_folders(path: &str, depth: usize) -> &str {
    let end = path.match_indices('/').nth(depth.saturating_sub(1));
    end.and_then(|(end, _)| path.get(..end)).unwrap_or(path)
}
