use seedbed_project::PythonVersion;
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType, Position};
use seedbed_python_semantic::Place;

use crate::diagnostic::ProjectDiagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::{DEFERRED_ANNOTATIONS, FileContext, ProjectContext};

const PLAIN_IMPORT: &str = "an import is a plain import, with no TYPE_CHECKING block";
const UNDECIDED: &str = "`project.requires-python` is missing or sets no lowest version, so this rule cannot decide whether annotations are deferred";

pub(crate) const BANNED_IMPORTS: Rule = Rule {
    name: "banned-imports",
    summary: "from __future__ import annotations or TYPE_CHECKING on Python 3.14 or later",
    advice: "annotations are deferred from Python 3.14; import plainly",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

struct Banned {
    module: &'static str,
    member: &'static str,
    reason: &'static str,
}

const BANNED: [Banned; 3] = [
    Banned {
        module: "__future__",
        member: "annotations",
        reason: "annotations are already deferred since Python 3.14",
    },
    Banned {
        module: "typing",
        member: "TYPE_CHECKING",
        reason: PLAIN_IMPORT,
    },
    Banned {
        module: "typing_extensions",
        member: "TYPE_CHECKING",
        reason: PLAIN_IMPORT,
    },
];

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    match project.config.target {
        None if project.files.is_empty() => {}
        None => {
            let position = Position { line: 0, column: 0 };
            found.push_path("pyproject.toml", position, UNDECIDED.to_owned());
        }
        Some(target) if is_deferred(target) => {
            for file in &project.files {
                check_file(file, found);
                check_quoted(file, found);
            }
        }
        Some(_) => {}
    }
}

fn is_deferred(target: PythonVersion) -> bool {
    target >= DEFERRED_ANNOTATIONS
}

fn check_file(file: &FileContext<'_>, found: &mut ProjectDiagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Alias, NodeType::Attribute]) {
        let banned = imported(file.ast, node).or_else(|| used(file, file.ast, Place::file(node)));
        let Some(banned) = banned else {
            continue;
        };
        match file.ast.enclosing_dotted_name(node) {
            Some(owner) => found.push_named(file, node, &owner, message(banned)),
            None => found.push(file, node, message(banned)),
        }
    }
}

fn check_quoted(file: &FileContext<'_>, found: &mut ProjectDiagnostics) {
    for (id, quoted) in file.semantic.quoted() {
        let ast = quoted.annotation.ast();
        for node in ast.of_kind(NodeType::Attribute) {
            let place = Place {
                quoted: Some(id),
                node,
            };
            if let Some(banned) = used(file, ast, place) {
                let range = file.semantic.range(file.ast, place);
                found.push_range(&file.place, range, message(banned));
            }
        }
    }
}

fn message(banned: &Banned) -> String {
    format!(
        "`{}.{}` is banned: {}",
        banned.module, banned.member, banned.reason
    )
}

fn imported(ast: &Ast, node: NodeId) -> Option<&'static Banned> {
    let NodeKind::Alias(alias) = ast.kind(node) else {
        return None;
    };
    let NodeKind::Stmt(Stmt::ImportFrom {
        module: Some(module),
        level: Some(0) | None,
        ..
    }) = ast.kind(ast.parent(node)?)
    else {
        return None;
    };
    let (module, member) = (ast.identifier(*module), ast.identifier(alias.name));
    BANNED
        .iter()
        .find(|banned| banned.module == module && banned.member == member)
}

fn used(file: &FileContext<'_>, tree: &Ast, place: Place) -> Option<&'static Banned> {
    let NodeKind::Expr(Expr::Attribute { attr, .. }) = tree.kind(place.node) else {
        return None;
    };
    let member = tree.identifier(*attr);
    if !BANNED.iter().any(|banned| banned.member == member) {
        return None;
    }
    let names = file.semantic.qualified_names(file.ast, place);
    BANNED.iter().find(|banned| {
        let path = format!("{}.{}", banned.module, banned.member);
        names.iter().any(|name| name.is(&path))
    })
}
