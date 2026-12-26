use std::collections::{HashMap, HashSet};

use seedbed_project::{DefinitionKind, Module, Resolved, Variable};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, Field, Position};
use seedbed_python_semantic::{Place, QualifiedName, Root};

use crate::diagnostic::ProjectDiagnostics;
use crate::house::annotation::{child_in, last_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};

const WORDS: [&str; 7] = [
    "token",
    "key",
    "password",
    "passwd",
    "secret",
    "credential",
    "pepper",
];
const READERS: [&str; 3] = ["get", "pop", "setdefault"];
const PYPROJECT: &str = "pyproject.toml";

pub(crate) const SECRET_REGISTRATION: Rule = Rule {
    name: "secret-registration",
    summary: "a credential field that redaction or the stripped environment does not know",
    advice: "read the credential in secrets() and name its environment variable in the stripped constant",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

struct Stripped<'config> {
    name: &'config str,
    variables: Option<HashSet<String>>,
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let (Some(class), Some(constant)) =
        (&project.config.config_class, &project.config.stripped_env)
    else {
        return;
    };
    let classes = classes(project, class);
    if classes.is_empty() {
        missing(found, "config_class", class, "class");
    }
    let variables = stripped(project, constant);
    if variables.is_none() {
        missing(found, "stripped_env", constant, "constant");
    }
    let stripped = Stripped {
        name: constant,
        variables,
    };
    for (file, class) in classes {
        check_class(file, class, &stripped, found);
    }
}

fn missing(found: &mut ProjectDiagnostics, key: &str, name: &str, kind: &str) {
    let message = format!("[tool.seedbed] {key} `{name}` names no {kind} in the project");
    found.push_path(PYPROJECT, Position { line: 0, column: 0 }, message);
}

fn names(project: &ProjectContext<'_>, name: &str) -> Vec<String> {
    match project.index.resolve(name) {
        Resolved::Names(names) => names,
        Resolved::Outside | Resolved::Missing => Vec::new(),
    }
}

fn classes<'run>(
    project: &'run ProjectContext<'run>,
    name: &str,
) -> Vec<(&'run FileContext<'run>, NodeId)> {
    let names = names(project, name);
    let definitions = names
        .iter()
        .flat_map(|name| project.index.definitions_of(name));
    definitions
        .filter(|(_, definition)| definition.kind == DefinitionKind::Class)
        .map(|(_, definition)| (&project.files[definition.file.at()], definition.node))
        .collect()
}

fn stripped(project: &ProjectContext<'_>, name: &str) -> Option<HashSet<String>> {
    let mut waiting = names(project, name);
    let has_variable = waiting
        .iter()
        .any(|name| !project.index.variables_of(name).is_empty());
    if !has_variable {
        return None;
    }
    let mut seen = HashSet::new();
    let mut found = HashSet::new();
    while let Some(name) = waiting.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        for variable in project.index.variables_of(&name) {
            read_variable(project, variable, &mut found, &mut waiting);
        }
    }
    Some(found)
}

fn read_variable(
    project: &ProjectContext<'_>,
    variable: &Variable,
    found: &mut HashSet<String>,
    waiting: &mut Vec<String>,
) {
    let ast = project.files[variable.file.at()].ast;
    let values = ast
        .children(variable.node)
        .filter(|child| ast.field(*child) == Some(Field::Value));
    for node in values.flat_map(|value| subtree(ast, value)) {
        if let Some(Constant::Text(text)) = ast.constant(node) {
            found.insert(text.into_owned());
        }
        if matches!(
            ast.kind(node),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        ) {
            waiting.extend(referred(project, variable, node));
        }
    }
}

fn referred(project: &ProjectContext<'_>, from: &Variable, node: NodeId) -> Vec<String> {
    let file = &project.files[from.file.at()];
    let indexed = project.index.file(from.file);
    let module = Module {
        name: project.index.graph().name(indexed.module).to_owned(),
        is_package: indexed.path.ends_with("__init__.py"),
        is_private: false,
        is_in_package: false,
    };
    let qualified = file.semantic.qualified_names(file.ast, Place::file(node));
    let mut written: Vec<String> = qualified
        .into_iter()
        .filter_map(|name| full_name(&module, name))
        .collect();
    if written.is_empty()
        && let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(node)
    {
        written.push(format!("{}.{}", module.name, file.ast.identifier(*id)));
    }
    written
        .iter()
        .flat_map(|name| names(project, name))
        .collect()
}

fn full_name(module: &Module, name: QualifiedName) -> Option<String> {
    match name.root {
        Root::Absolute => Some(name.path),
        Root::Local => Some(format!("{}.{}", module.name, name.path)),
        Root::Relative(level) => module.resolve(level, Some(&name.path)),
    }
}

fn subtree(ast: &Ast, root: NodeId) -> Vec<NodeId> {
    let mut found = Vec::new();
    let mut waiting = vec![root];
    while let Some(node) = waiting.pop() {
        found.push(node);
        let start = waiting.len();
        waiting.extend(ast.children(node));
        waiting[start..].reverse();
    }
    found
}

fn is_credential(name: &str) -> bool {
    let last = name.rsplit('_').next().unwrap_or(name);
    let single = last.strip_suffix('s').unwrap_or(last);
    WORDS.contains(&last)
        || WORDS.contains(&single)
        || name.contains("apikey")
        || name.contains("private_key")
        || name == "database_url"
}

fn credentials(ast: &Ast, class: NodeId) -> Vec<(NodeId, String)> {
    body(ast, class)
        .filter_map(|statement| {
            let NodeKind::Stmt(Stmt::AnnAssign { target, .. }) = ast.kind(statement) else {
                return None;
            };
            let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target) else {
                return None;
            };
            let name = ast.identifier(*id);
            is_credential(&name).then(|| (statement, name.into_owned()))
        })
        .collect()
}

fn body(ast: &Ast, class: NodeId) -> impl Iterator<Item = NodeId> + '_ {
    ast.children(class)
        .filter(move |child| ast.field(*child) == Some(Field::Body))
}

fn method(ast: &Ast, class: NodeId, name: &str) -> Option<NodeId> {
    body(ast, class).find(|child| ast.function_name(*child).as_deref() == Some(name))
}

fn check_class(
    file: &FileContext<'_>,
    class: NodeId,
    stripped: &Stripped<'_>,
    found: &mut ProjectDiagnostics,
) {
    let ast = file.ast;
    let fields = credentials(ast, class);
    if fields.is_empty() {
        return;
    }
    let shown = ast.dotted_name(class).unwrap_or_default();
    let (Some(secrets), Some(from_env)) = (
        method(ast, class, "secrets"),
        method(ast, class, "from_env"),
    ) else {
        let message =
            format!("{shown} has no secrets() or from_env(); credentials cannot be registered");
        found.push_named(file, class, &shown, message);
        return;
    };
    let reads = self_reads(ast, secrets);
    let envs = env_reads(file, from_env);
    for (statement, field) in fields {
        let subject = format!("{shown}.{field}");
        let mut problems = Vec::new();
        if !reads.contains(&field) {
            problems.push(format!(
                "credential {field} is not read in secrets(), so redaction never sees it"
            ));
        }
        match envs.get(&field) {
            None => problems.push(format!(
                "credential {field} is not read from an env var in from_env; the checker cannot see it"
            )),
            Some(read) => problems.extend(unnamed(&field, read, stripped)),
        }
        for message in problems {
            found.push_named(file, statement, &subject, message);
        }
    }
}

fn unnamed(field: &str, read: &[String], stripped: &Stripped<'_>) -> Vec<String> {
    let Some(known) = &stripped.variables else {
        return Vec::new();
    };
    read.iter()
        .filter(|name| !known.contains(*name))
        .map(|name| {
            format!(
                "credential {field} reads {name}, which {} does not name",
                stripped.name
            )
        })
        .collect()
}

fn self_reads(ast: &Ast, secrets: NodeId) -> HashSet<String> {
    subtree(ast, secrets)
        .into_iter()
        .filter_map(|node| {
            let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) else {
                return None;
            };
            let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
                return None;
            };
            (ast.identifier(*id) == "self").then(|| ast.identifier(*attr).into_owned())
        })
        .collect()
}

fn env_reads(file: &FileContext<'_>, from_env: NodeId) -> HashMap<String, Vec<String>> {
    let ast = file.ast;
    let mut locals = HashMap::new();
    let mut fields = HashMap::new();
    for node in subtree(ast, from_env) {
        if let Some((local, value)) = assigned_local(ast, node) {
            let read = env_names(file, value, &locals);
            if !read.is_empty() {
                locals.insert(local, read);
            }
        }
        if let NodeKind::Keyword(keyword) = ast.kind(node)
            && let Some(field) = keyword.arg
        {
            let read = env_names(file, keyword.value, &locals);
            if !read.is_empty() {
                fields.insert(ast.identifier(field).into_owned(), read);
            }
        }
    }
    fields
}

fn assigned_local(ast: &Ast, node: NodeId) -> Option<(String, NodeId)> {
    let kind = ast.kind(node);
    let (target, value) = if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind {
        let [target] = ast.list(*targets) else {
            return None;
        };
        (*target, *value)
    } else if let NodeKind::Stmt(Stmt::AnnAssign { target, .. }) = kind {
        (*target, child_in(ast, node, Field::Value)?)
    } else {
        return None;
    };
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return None;
    };
    Some((ast.identifier(*id).into_owned(), value))
}

fn env_names(
    file: &FileContext<'_>,
    value: NodeId,
    locals: &HashMap<String, Vec<String>>,
) -> Vec<String> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    for node in subtree(file.ast, value) {
        for name in read_names(file, node, locals) {
            if seen.insert(name.clone()) {
                found.push(name);
            }
        }
    }
    found
}

fn read_names(
    file: &FileContext<'_>,
    node: NodeId,
    locals: &HashMap<String, Vec<String>>,
) -> Vec<String> {
    let ast = file.ast;
    let kind = ast.kind(node);
    let read = if let NodeKind::Expr(Expr::Call { func, args, .. }) = kind {
        called_name(file, *func, ast.list(*args))
    } else if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
        is_environment(ast, *value)
            .then(|| text(ast, *slice))
            .flatten()
    } else if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        return locals
            .get(ast.identifier(*id).as_ref())
            .cloned()
            .unwrap_or_default();
    } else {
        None
    };
    read.into_iter().collect()
}

fn called_name(file: &FileContext<'_>, func: NodeId, args: &[NodeId]) -> Option<String> {
    let ast = file.ast;
    let reads = matches!(
        ast.kind(func),
        NodeKind::Expr(Expr::Attribute { value, attr, .. })
            if is_environment(ast, *value) && READERS.contains(&&*ast.identifier(*attr))
    );
    let names = file.semantic.qualified_names(ast, Place::file(func));
    if reads || names.iter().any(|name| name.is("os.getenv")) {
        return args.first().and_then(|first| text(ast, *first));
    }
    if let Some(given) = args.iter().position(|arg| is_environment(ast, *arg)) {
        return args.get(given + 1).and_then(|next| text(ast, *next));
    }
    helper_read(ast, func, args)
}

fn helper_read(ast: &Ast, func: NodeId, args: &[NodeId]) -> Option<String> {
    if let NodeKind::Expr(Expr::Attribute { value, .. }) = ast.kind(func)
        && !matches!(
            ast.kind(*value),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        )
    {
        return None;
    }
    let name = args.first().and_then(|first| text(ast, *first))?;
    let is_variable = name.chars().any(|one| one.is_ascii_uppercase())
        && name
            .chars()
            .all(|one| one.is_ascii_uppercase() || one.is_ascii_digit() || one == '_');
    is_variable.then_some(name)
}

fn is_environment(ast: &Ast, node: NodeId) -> bool {
    last_name(ast, node).is_some_and(|name| name == "environ" || name == "env")
}

fn text(ast: &Ast, node: NodeId) -> Option<String> {
    let Some(Constant::Text(text)) = ast.constant(node) else {
        return None;
    };
    Some(text.into_owned())
}
