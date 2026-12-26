use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_project::{PathPattern, Role};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{NodeType, Position};
use seedbed_python_semantic::Place;

use crate::diagnostic::{Diagnostics, ProjectDiagnostics};
use crate::house::reporting::report;
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};

const MODULES: [&str; 4] = ["subprocess", "pty", "multiprocessing", "asyncio.subprocess"];
const ASYNC_CALLS: [&str; 2] = ["create_subprocess_exec", "create_subprocess_shell"];
const SUBPROCESS_CALLS: [&str; 7] = [
    "run",
    "Popen",
    "check_output",
    "check_call",
    "call",
    "getoutput",
    "getstatusoutput",
];

pub(crate) const PROCESS_STARTS: Rule = Rule {
    name: "process-starts",
    summary: "a process started outside the modules that own processes",
    advice: "start the process in a module listed in owners.processes and import that",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::FileAndProject {
        file: check_file,
        project: check_owners,
    },
};

struct Start {
    node: NodeId,
    name: String,
}

fn check_owners(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    for owner in &project.config.owners.processes {
        if !exists(project, owner) {
            let message = format!(
                "owners.processes names `{}`, which covers nothing; delete the entry",
                owner.as_str()
            );
            let position = Position { line: 0, column: 0 };
            found.push_path("pyproject.toml", position, message);
        }
    }
}

fn exists(project: &ProjectContext<'_>, owner: &PathPattern) -> bool {
    if owner.as_str().contains(['*', '?']) {
        return project
            .files
            .iter()
            .any(|file| owner.covers(file.place.path));
    }
    project.root.join(owner.as_str()).exists()
}

fn check_file(file: &FileContext<'_>, found: &mut Diagnostics) {
    let owners = &file.config.owners.processes;
    if owners.iter().any(|owner| owner.covers(file.place.path)) {
        return;
    }
    let aliases = os_aliases(file);
    let mut starts = Vec::new();
    let mut launched = Vec::new();
    for node in file.ast.nodes() {
        add_starts(file, node, &aliases, &mut starts);
        if launches_subprocess(file, node) {
            launched.push(Start {
                node,
                name: "subprocess".to_owned(),
            });
        }
    }
    if !starts.iter().any(|start| start.name == "subprocess") {
        starts.append(&mut launched);
    }
    let mut seen = HashSet::new();
    for Start { node, name } in starts {
        let line = file.place.lines.position(file.ast.range(node).start).line;
        if seen.insert((line, name.clone())) {
            let message =
                format!("{name} starts a process outside the modules in owners.processes");
            report(found, file, node, message);
        }
    }
}

fn add_starts(
    file: &FileContext<'_>,
    node: NodeId,
    aliases: &HashSet<Cow<'_, str>>,
    starts: &mut Vec<Start>,
) {
    let named = |name: String| Start { node, name };
    match file.ast.kind(node) {
        NodeKind::Stmt(Stmt::Import { .. }) => {
            let modules = imported(file, node, "");
            starts.extend(modules.filter(|name| is_spawning(name)).map(named));
        }
        NodeKind::Stmt(Stmt::ImportFrom {
            module: Some(module),
            level: None | Some(0),
            ..
        }) => starts.extend(from_import(file, node, *module).into_iter().map(named)),
        NodeKind::Expr(Expr::Name { id, .. }) => {
            let name = file.ast.identifier(*id);
            if ASYNC_CALLS.contains(&name.as_ref()) {
                starts.push(named(name.into_owned()));
            }
        }
        NodeKind::Expr(Expr::Attribute { value, attr, .. }) => {
            let attr = file.ast.identifier(*attr);
            if is_os_call(&attr) && is_os(file, *value, aliases) {
                starts.push(named(format!("os.{attr}")));
            } else if ASYNC_CALLS.contains(&attr.as_ref()) {
                starts.push(named(attr.into_owned()));
            }
        }
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_)
        | NodeKind::Comprehension(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_) => {}
    }
}

fn imported<'run>(
    file: &'run FileContext<'_>,
    statement: NodeId,
    prefix: &'run str,
) -> impl Iterator<Item = String> + 'run {
    file.ast.children(statement).filter_map(move |child| {
        let NodeKind::Alias(alias) = file.ast.kind(child) else {
            return None;
        };
        Some(format!("{prefix}{}", file.ast.identifier(alias.name)))
    })
}

fn from_import(file: &FileContext<'_>, statement: NodeId, module: TextRange) -> Vec<String> {
    let module = file.ast.identifier(module);
    if is_spawning(&module) {
        return vec![module.into_owned()];
    }
    let prefix = format!("{module}.");
    imported(file, statement, &prefix)
        .filter(|name| is_spawning(name))
        .collect()
}

fn is_spawning(name: &str) -> bool {
    let in_module = MODULES.iter().any(|module| {
        name.strip_prefix(module)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    });
    let last = name.rsplit('.').next().unwrap_or_default();
    in_module || name.strip_prefix("os.").is_some_and(is_os_call) || ASYNC_CALLS.contains(&last)
}

fn is_os_call(name: &str) -> bool {
    let fixed = [
        "system",
        "popen",
        "posix_spawn",
        "posix_spawnp",
        "fork",
        "forkpty",
        "*",
    ];
    if fixed.contains(&name) {
        return true;
    }
    let family = name
        .strip_prefix("exec")
        .or_else(|| name.strip_prefix("spawn"));
    let rest = family.and_then(|rest| rest.strip_prefix(['l', 'v']));
    rest.is_some_and(|rest| {
        let rest = rest.strip_prefix('p').unwrap_or(rest);
        rest.is_empty() || rest == "e"
    })
}

fn qualified(file: &FileContext<'_>, node: NodeId) -> Option<String> {
    let name = file.semantic.qualified_name(file.ast, Place::file(node))?;
    Some(name.path)
}

fn is_os(file: &FileContext<'_>, value: NodeId, aliases: &HashSet<Cow<'_, str>>) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(value) else {
        return false;
    };
    aliases.contains(&*file.ast.identifier(*id)) || qualified(file, value).as_deref() == Some("os")
}

fn os_aliases<'run>(file: &FileContext<'run>) -> HashSet<Cow<'run, str>> {
    let mut aliases = HashSet::new();
    for node in file.ast.of_kind(NodeType::Assign) {
        let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = file.ast.kind(node) else {
            continue;
        };
        if qualified(file, *value).as_deref() != Some("os") {
            continue;
        }
        for target in file.ast.list(*targets) {
            if let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(*target) {
                aliases.insert(file.ast.identifier(*id));
            }
        }
    }
    aliases
}

fn launches_subprocess(file: &FileContext<'_>, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { .. }) = file.ast.kind(node) else {
        return false;
    };
    file.ast.children(node).any(|child| {
        if let NodeKind::Keyword(keyword) = file.ast.kind(child) {
            return is_subprocess_function(file, keyword.value);
        }
        is_subprocess_function(file, child)
    })
}

fn is_subprocess_function(file: &FileContext<'_>, node: NodeId) -> bool {
    let Some(path) = qualified(file, node) else {
        return false;
    };
    let Some((module, name)) = path.rsplit_once('.') else {
        return false;
    };
    module.rsplit('.').next() == Some("subprocess") && SUBPROCESS_CALLS.contains(&name)
}
