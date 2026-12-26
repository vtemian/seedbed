use std::fs;
use std::path::Path;

use seedbed_python::{NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IMPORT_SELF: Rule = Rule {
    name: "import-self",
    summary: "a module that imports itself",
    advice: "delete the import and use the names directly",
    origin: Origin::Ruff("PLW0406"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let path = file.place.path;
    let (folder, file_name) = path.rsplit_once('/').unwrap_or(("", path));
    let stem = file_name
        .rsplit_once('.')
        .map_or(file_name, |(stem, _)| stem);
    let mut module = None;
    for statement in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        if !may_import(file.ast, statement, stem) {
            continue;
        }
        let module = module.get_or_insert_with(|| module_path(&file.root.join(folder), stem));
        if let Some(module) = module {
            check_import(file, (statement, module), found);
        }
    }
}

fn may_import(ast: &Ast, statement: NodeId, stem: &str) -> bool {
    ast.children(statement).any(|child| {
        alias_name(ast, child).is_some_and(|name| name.rsplit('.').next() == Some(stem))
    })
}

fn alias_name(ast: &Ast, node: NodeId) -> Option<String> {
    let NodeKind::Alias(alias) = ast.kind(node) else {
        return None;
    };
    Some(dotted(ast, alias.name))
}

fn module_path(folder: &Path, stem: &str) -> Option<Vec<String>> {
    let folder = fs::canonicalize(folder).ok()?;
    let mut parts: Vec<String> = folder
        .ancestors()
        .take_while(|folder| folder.join("__init__.py").is_file())
        .map(|folder| Some(folder.file_name()?.to_string_lossy().into_owned()))
        .collect::<Option<_>>()?;
    if parts.is_empty() {
        return None;
    }
    parts.reverse();
    parts.push(stem.to_owned());
    Some(parts)
}

fn dotted(ast: &Ast, range: TextRange) -> String {
    ast.identifier(range)
        .chars()
        .filter(|letter| !letter.is_whitespace() && *letter != '\\')
        .collect()
}

fn check_import(
    file: &FileContext<'_>,
    (statement, module): (NodeId, &[String]),
    found: &mut Diagnostics,
) {
    let ast = file.ast;
    let aliases = ast
        .children(statement)
        .filter_map(|child| Some((child, alias_name(ast, child)?)));
    let NodeKind::Stmt(Stmt::ImportFrom {
        module: written,
        level,
        ..
    }) = ast.kind(statement)
    else {
        for (node, name) in aliases {
            if name.split('.').eq(module) {
                found.push(file, node, format!("module `{name}` imports itself"));
            }
        }
        return;
    };
    let Some((last, parents)) = module.split_last() else {
        return;
    };
    let written = written.map(|written| dotted(ast, written));
    let level = level.and_then(|level| usize::try_from(level).ok());
    let Some(imported) = imported_module(module, level.unwrap_or_default(), written) else {
        return;
    };
    if !imported.split('.').eq(parents) {
        return;
    }
    let mut aliases = aliases;
    if let Some((node, name)) = aliases.find(|(_, name)| name == last) {
        let message = format!("module `{imported}.{name}` imports itself");
        found.push(file, node, message);
    }
}

fn imported_module(module: &[String], level: usize, written: Option<String>) -> Option<String> {
    if level == 0 {
        return Some(written.unwrap_or_default());
    }
    if level >= module.len() {
        return None;
    }
    let mut imported = module.get(..module.len() - level)?.join(".");
    if let Some(written) = written {
        imported.push('.');
        imported.push_str(&written);
    }
    Some(imported)
}
