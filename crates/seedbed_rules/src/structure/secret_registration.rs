use std::collections::{HashMap, HashSet};

use seedbed_project::{DefinitionKind, Resolved};
use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Constant, Field, Position};
use seedbed_python_semantic::Place;

use crate::diagnostic::ProjectDiagnostics;
use crate::house::annotation::last_name;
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
    let names = names(project, name);
    let mut variables = names
        .iter()
        .flat_map(|name| project.index.variables_of(name))
        .peekable();
    variables.peek()?;
    let mut found = HashSet::new();
    for variable in variables {
        let ast = project.files[variable.file.at()].ast;
        let values = ast
            .children(variable.node)
            .filter(|child| ast.field(*child) == Some(Field::Value));
        for node in values.flat_map(|value| subtree(ast, value)) {
            if let Some(Constant::Text(text)) = ast.constant(node) {
                found.insert(text.into_owned());
            }
        }
    }
    Some(found)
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
    body(ast, class).find(|child| ast.function_name(*child) == Some(name))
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
            Some(name) if stripped.variables.as_ref().is_some_and(|known| !known.contains(name)) => {
                problems.push(format!(
                    "credential {field} reads {name}, which {} does not name",
                    stripped.name
                ));
            }
            Some(_) => {}
        }
        for message in problems {
            found.push_named(file, statement, &subject, message);
        }
    }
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

fn env_reads(file: &FileContext<'_>, from_env: NodeId) -> HashMap<String, String> {
    let ast = file.ast;
    let mut locals = HashMap::new();
    let mut fields = HashMap::new();
    for node in subtree(ast, from_env) {
        let kind = ast.kind(node);
        if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind
            && let [target] = ast.list(*targets)
            && let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*target)
            && let Some(name) = env_name(file, *value, &locals)
        {
            locals.insert(ast.identifier(*id).into_owned(), name);
        }
        if let NodeKind::Keyword(keyword) = kind
            && let Some(field) = keyword.arg
            && let Some(name) = env_name(file, keyword.value, &locals)
        {
            fields.insert(ast.identifier(field).into_owned(), name);
        }
    }
    fields
}

fn env_name(
    file: &FileContext<'_>,
    value: NodeId,
    locals: &HashMap<String, String>,
) -> Option<String> {
    subtree(file.ast, value)
        .into_iter()
        .find_map(|node| read_name(file, node, locals))
}

fn read_name(
    file: &FileContext<'_>,
    node: NodeId,
    locals: &HashMap<String, String>,
) -> Option<String> {
    let ast = file.ast;
    let kind = ast.kind(node);
    if let NodeKind::Expr(Expr::Call { func, args, .. }) = kind {
        return called_name(file, *func, ast.list(*args));
    }
    if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
        return is_environment(ast, *value).then(|| text(ast, *slice))?;
    }
    if let NodeKind::Expr(Expr::Name { id, .. }) = kind {
        return locals.get(ast.identifier(*id).as_ref()).cloned();
    }
    None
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
    let given = args.iter().position(|arg| is_environment(ast, *arg))?;
    args.get(given + 1).and_then(|next| text(ast, *next))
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
