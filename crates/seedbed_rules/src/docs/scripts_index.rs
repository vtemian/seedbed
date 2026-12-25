use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use seedbed_python::{Alias, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{NodeType, Position};

use super::markdown::{lines, spans};
use super::standard_library::STANDARD_LIBRARY;
use super::{WHOLE_FILE, files_within, is_child_of, name_of, text_of};
use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};

const SCRIPTS: &str = "scripts";
const INDEX: &str = "scripts/README.md";
const SUFFIXES: [&str; 2] = [".py", ".sh"];

pub(crate) const SCRIPTS_INDEX: Rule = Rule {
    name: "scripts-index",
    summary: "scripts/ is not indexed in its README, or something imports from it",
    advice: "name each script in scripts/README.md and import nothing from scripts",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

fn check(context: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    if !context.root.join(SCRIPTS).is_dir() {
        return;
    }
    let scripts: BTreeSet<String> = files_within(context, found, SCRIPTS)
        .iter()
        .filter(|path| is_child_of(path, SCRIPTS))
        .map(|path| name_of(path).to_owned())
        .filter(|name| SUFFIXES.iter().any(|suffix| name.ends_with(suffix)))
        .collect();
    check_index(context, found, &scripts);
    check_imports(context, found, &scripts);
}

fn check_index(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
    scripts: &BTreeSet<String>,
) {
    let named = named_scripts(context, found);
    for name in scripts.iter().filter(|name| !named.contains_key(*name)) {
        let message = format!("{name} is in scripts/ and not in the index");
        found.push_path(INDEX, WHOLE_FILE, message);
    }
    let folder = context.root.join(SCRIPTS);
    for (name, position) in &named {
        if !folder.join(name).is_file() {
            let message = format!("{name} is in the index and not in scripts/");
            found.push_path(INDEX, *position, message);
        }
    }
}

fn named_scripts(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
) -> BTreeMap<String, Position> {
    let mut named = BTreeMap::new();
    if !context.root.join(INDEX).exists() {
        return named;
    }
    let Some(text) = text_of(context, found, INDEX) else {
        return named;
    };
    let found_spans = spans(&lines(&text));
    for span in found_spans
        .into_iter()
        .filter(|span| is_script_name(&span.text))
    {
        let position = Position {
            line: span.number,
            column: span.column,
        };
        named.entry(span.text).or_insert(position);
    }
    named
}

fn is_script_name(text: &str) -> bool {
    let plain = text
        .chars()
        .all(|found| found.is_ascii_alphanumeric() || matches!(found, '_' | '.' | '-'));
    plain
        && SUFFIXES.iter().any(|suffix| {
            text.strip_suffix(suffix)
                .is_some_and(|stem| !stem.is_empty())
        })
}

fn check_imports(
    context: &ProjectContext<'_>,
    found: &mut ProjectDiagnostics,
    scripts: &BTreeSet<String>,
) {
    let outside = || {
        context
            .files
            .iter()
            .filter(|file| !Path::new(file.place.path).starts_with(SCRIPTS))
    };
    let elsewhere: BTreeSet<&str> = outside()
        .filter_map(|file| file.module?.name.split('.').next())
        .collect();
    let stems: BTreeSet<&str> = scripts
        .iter()
        .filter_map(|name| name.strip_suffix(".py"))
        .filter(|stem| !STANDARD_LIBRARY.contains(stem) && !elsewhere.contains(stem))
        .collect();
    for file in outside() {
        for node in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
            for module in imported(file, node, &stems) {
                found.push(file, node, format!("imports {module} from scripts/"));
            }
        }
    }
}

fn imported(file: &FileContext<'_>, node: NodeId, stems: &BTreeSet<&str>) -> Vec<String> {
    let ast = file.ast;
    let names = |list| {
        ast.list(list).iter().filter_map(|alias| {
            let NodeKind::Alias(Alias { name, .. }) = ast.kind(*alias) else {
                return None;
            };
            Some(ast.identifier(*name).into_owned())
        })
    };
    let NodeKind::Stmt(statement) = ast.kind(node) else {
        return Vec::new();
    };
    if let Stmt::Import { names: listed } = statement {
        return names(*listed)
            .filter_map(|module| from_scripts(&module, stems))
            .collect();
    }
    let Stmt::ImportFrom {
        module: Some(module),
        names: listed,
        level,
    } = statement
    else {
        return Vec::new();
    };
    if level.unwrap_or_default() != 0 {
        return Vec::new();
    }
    let module = ast.identifier(*module);
    if module == SCRIPTS {
        return names(*listed).collect();
    }
    from_scripts(&module, stems).into_iter().collect()
}

fn from_scripts(module: &str, stems: &BTreeSet<&str>) -> Option<String> {
    let mut parts = module.split('.');
    let first = parts.next()?;
    if first == SCRIPTS {
        return Some(parts.next().unwrap_or(SCRIPTS).to_owned());
    }
    stems.contains(first).then(|| first.to_owned())
}
