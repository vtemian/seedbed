use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Operator, Stmt};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::{BindingKind, Place, Resolution, Root};

use crate::diagnostic::Diagnostics;
use crate::house::annotation::{assigned_value, declared_annotation, last_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const PATH: &str = "pathlib.Path";
const TEST_CLIENTS: [&str; 2] = ["fastapi.testclient", "starlette.testclient"];
const TEST_CLIENT: &str = "TestClient runs the app on a second event loop; use httpx.AsyncClient";
const THREAD_BRIDGES: [&str; 2] = ["run_in_executor", "run_in_threadpool"];
const HTTP_CLIENT: &str = "httpx.AsyncClient";
const PROCESS: &str = "asyncio.create_subprocess_exec";
const THREAD: &str = "asyncio.to_thread";
const BLOCKING: [(&str, &str); 34] = [
    ("builtins.open", THREAD),
    ("httpx.Client", HTTP_CLIENT),
    ("httpx.delete", HTTP_CLIENT),
    ("httpx.get", HTTP_CLIENT),
    ("httpx.patch", HTTP_CLIENT),
    ("httpx.post", HTTP_CLIENT),
    ("httpx.put", HTTP_CLIENT),
    ("httpx.request", HTTP_CLIENT),
    ("httpx.stream", HTTP_CLIENT),
    ("io.open", THREAD),
    ("psycopg.Connection", "psycopg.AsyncConnection"),
    ("psycopg.connect", "psycopg.AsyncConnection.connect"),
    (
        "psycopg_pool.ConnectionPool",
        "psycopg_pool.AsyncConnectionPool",
    ),
    ("requests.Session", HTTP_CLIENT),
    ("requests.delete", HTTP_CLIENT),
    ("requests.get", HTTP_CLIENT),
    ("requests.head", HTTP_CLIENT),
    ("requests.options", HTTP_CLIENT),
    ("requests.patch", HTTP_CLIENT),
    ("requests.post", HTTP_CLIENT),
    ("requests.put", HTTP_CLIENT),
    ("requests.request", HTTP_CLIENT),
    ("requests.session", HTTP_CLIENT),
    ("sqlalchemy.create_engine", "create_async_engine"),
    ("sqlalchemy.engine.create_engine", "create_async_engine"),
    (
        "sqlalchemy.orm.Session",
        "sqlalchemy.ext.asyncio.AsyncSession",
    ),
    (
        "sqlalchemy.orm.scoped_session",
        "sqlalchemy.ext.asyncio.async_scoped_session",
    ),
    (
        "sqlalchemy.orm.sessionmaker",
        "sqlalchemy.ext.asyncio.async_sessionmaker",
    ),
    ("subprocess.call", PROCESS),
    ("subprocess.check_call", PROCESS),
    ("subprocess.check_output", PROCESS),
    ("subprocess.getoutput", PROCESS),
    ("subprocess.run", PROCESS),
    ("time.sleep", "asyncio.sleep"),
];

pub(crate) const SYNC_IN_ASYNC: Rule = Rule {
    name: "sync-in-async",
    summary: "a blocking call in async code or a thread bridge outside tests, or TestClient in a test",
    advice: "await an async driver; a thread is only for work with no async form, listed in the allow table",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.place.role == Role::Test {
        return check_test_clients(file, found);
    }
    let mut attributes = None;
    let blocked = async_nodes(file.ast);
    for node in file.ast.of_kind(NodeType::Call) {
        let NodeKind::Expr(Expr::Call { func, args, .. }) = file.ast.kind(node) else {
            continue;
        };
        let is_blocked = blocked.contains(&node.0);
        let is_attribute = matches!(file.ast.kind(*func), NodeKind::Expr(Expr::Attribute { .. }));
        let names = if is_blocked || !is_attribute {
            qualified(file, *func)
        } else {
            Vec::new()
        };
        if is_blocked {
            check_blocking(file, node, &names, found);
            check_path_open(file, node, *func, &mut attributes, found);
        }
        check_bridge(file, node, *func, &names, found);
        if is_named(file.ast, *func, &names, "to_thread") {
            check_thread(file, node, file.ast.list(*args).first().copied(), found);
        }
    }
}

fn async_nodes(ast: &Ast) -> HashSet<u32> {
    let mut found = HashSet::new();
    let bodies = |function| {
        let children = ast.children(function);
        children.filter(|child| ast.field(*child) == Some(Field::Body))
    };
    let mut waiting: Vec<NodeId> = ast
        .of_kind(NodeType::AsyncFunctionDef)
        .flat_map(bodies)
        .collect();
    while let Some(node) = waiting.pop() {
        found.insert(node.0);
        let is_function = is_function(ast.kind(node));
        let children = ast.children(node);
        waiting.extend(
            children.filter(|child| !is_function || ast.field(*child) != Some(Field::Body)),
        );
    }
    found
}

fn is_function(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Stmt(Stmt::FunctionDef { .. } | Stmt::AsyncFunctionDef { .. })
            | NodeKind::Expr(Expr::Lambda { .. })
    )
}

fn qualified(file: &FileContext<'_>, node: NodeId) -> Vec<String> {
    let names = file.semantic.qualified_names(file.ast, Place::file(node));
    names
        .into_iter()
        .filter(|name| name.root == Root::Absolute)
        .map(|name| name.path)
        .collect()
}

fn check_blocking(file: &FileContext<'_>, call: NodeId, names: &[String], found: &mut Diagnostics) {
    let listed = BLOCKING
        .iter()
        .find(|(blocking, _)| names.iter().any(|name| name == blocking));
    if let Some((blocking, replacement)) = listed {
        let shown = blocking.strip_prefix("builtins.").unwrap_or(blocking);
        let message = format!("{shown} is synchronous; use {}", advised(replacement));
        found.push(file, call, message);
    }
}

fn advised(replacement: &str) -> Cow<'_, str> {
    if replacement == THREAD {
        return format!("{THREAD} and list the function in the allow table").into();
    }
    replacement.into()
}

type PathAttributes<'ast> = HashSet<(u32, Cow<'ast, str>)>;

fn check_path_open<'ast>(
    file: &FileContext<'ast>,
    call: NodeId,
    func: NodeId,
    attributes: &mut Option<PathAttributes<'ast>>,
    found: &mut Diagnostics,
) {
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = file.ast.kind(func) else {
        return;
    };
    if file.ast.identifier(*attr) != "open" {
        return;
    }
    let attributes = attributes.get_or_insert_with(|| path_attributes(file));
    if is_path(file, *value, attributes) {
        let message = format!("Path.open is synchronous; use {}", advised(THREAD));
        found.push(file, call, message);
    }
}

fn is_path(file: &FileContext<'_>, node: NodeId, attributes: &PathAttributes<'_>) -> bool {
    let ast = file.ast;
    let mut node = node;
    while let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Div,
        ..
    }) = ast.kind(node)
    {
        node = *left;
    }
    if names_path(file, node) || is_path_call(file, node) {
        return true;
    }
    if let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) {
        return class_of(file, node, *value)
            .is_some_and(|class| attributes.contains(&(class.0, ast.identifier(*attr))));
    }
    is_path_variable(file, node)
}

fn names_path(file: &FileContext<'_>, node: NodeId) -> bool {
    qualified(file, node).iter().any(|name| name == PATH)
}

fn is_path_call(file: &FileContext<'_>, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(node) else {
        return false;
    };
    names_path(file, *func)
}

fn bindings_of(file: &FileContext<'_>, name: NodeId) -> Vec<(BindingKind, NodeId)> {
    let semantic = file.semantic;
    let Some(reference) = semantic.reference_at(Place::file(name)) else {
        return Vec::new();
    };
    let Resolution::Symbol(symbol) = semantic.reference(reference).resolution else {
        return Vec::new();
    };
    let bindings = semantic.symbol(symbol).bindings.iter();
    bindings
        .map(|binding| semantic.binding(*binding))
        .filter(|binding| binding.place.quoted.is_none())
        .map(|binding| (binding.kind, binding.place.node))
        .collect()
}

fn is_path_variable(file: &FileContext<'_>, name: NodeId) -> bool {
    bindings_of(file, name).into_iter().any(|(_, bound)| {
        declared_annotation(file.ast, bound)
            .is_some_and(|annotation| is_path_annotation(file, annotation))
            || assigned_value(file.ast, bound).is_some_and(|value| is_path_call(file, value))
    })
}

fn is_path_annotation(file: &FileContext<'_>, annotation: NodeId) -> bool {
    let ast = file.ast;
    let mut waiting = vec![annotation];
    while let Some(node) = waiting.pop() {
        let kind = ast.kind(node);
        if let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::BitOr,
            right,
        }) = kind
        {
            waiting.extend([*left, *right]);
        } else if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
            let base = last_name(ast, *value);
            if base.is_some_and(|base| base == "Optional" || base == "Annotated") {
                waiting.push(first_member(ast, *slice));
            }
        } else if names_path(file, node) || is_quoted_path(ast, node) {
            return true;
        }
    }
    false
}

fn first_member(ast: &Ast, slice: NodeId) -> NodeId {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(slice) {
        return ast.list(*elts).first().copied().unwrap_or(slice);
    }
    slice
}

fn is_quoted_path(ast: &Ast, node: NodeId) -> bool {
    ast.quoted_annotation(node).is_some_and(|inner| {
        let inner = inner.ast();
        last_name(inner, inner.root()).is_some_and(|name| name == "Path")
    })
}

fn class_of(file: &FileContext<'_>, attribute: NodeId, owner: NodeId) -> Option<NodeId> {
    let ast = file.ast;
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(owner) else {
        return None;
    };
    let name = ast.identifier(*id);
    if name == "self" || name == "cls" {
        return ast.enclosing_class(attribute);
    }
    bindings_of(file, owner).into_iter().find_map(|(_, bound)| {
        let annotation = declared_annotation(ast, bound)?;
        let classes = bindings_of(file, annotation).into_iter();
        classes
            .filter(|(kind, _)| *kind == BindingKind::Class)
            .map(|(_, class)| class)
            .next()
    })
}

fn path_attributes<'ast>(file: &FileContext<'ast>) -> PathAttributes<'ast> {
    let ast = file.ast;
    let mut found = HashSet::new();
    for node in ast.of_kinds(&[NodeType::AnnAssign, NodeType::Assign]) {
        let kind = ast.kind(node);
        let target = if let NodeKind::Stmt(Stmt::AnnAssign {
            target, annotation, ..
        }) = kind
            && is_path_annotation(file, *annotation)
        {
            *target
        } else if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = kind
            && is_path_call(file, *value)
            && let [target] = ast.list(*targets)
        {
            *target
        } else {
            continue;
        };
        let Some(class) = ast.enclosing_class(node) else {
            continue;
        };
        if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target)
            && ast.parent(node).is_some_and(|parent| parent.0 == class.0)
        {
            found.insert((class.0, ast.identifier(*id)));
        }
        if let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(target)
            && matches!(ast.kind(*value), NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "self")
        {
            found.insert((class.0, ast.identifier(*attr)));
        }
    }
    found
}

fn is_named(ast: &Ast, func: NodeId, names: &[String], wanted: &str) -> bool {
    last_name(ast, func).is_some_and(|name| name == wanted)
        || names
            .iter()
            .any(|name| name.rsplit('.').next() == Some(wanted))
}

fn check_bridge(
    file: &FileContext<'_>,
    call: NodeId,
    func: NodeId,
    names: &[String],
    found: &mut Diagnostics,
) {
    let bridge = THREAD_BRIDGES
        .iter()
        .find(|bridge| is_named(file.ast, func, names, bridge));
    if let Some(bridge) = bridge {
        let message = format!("{bridge} is a thread bridge; use {}", advised(THREAD));
        found.push(file, call, message);
    }
}

fn check_thread(
    file: &FileContext<'_>,
    call: NodeId,
    target: Option<NodeId>,
    found: &mut Diagnostics,
) {
    let Some(target) = target.and_then(|target| written(file.ast, target)) else {
        let message =
            "to_thread runs an unnamed callable on a thread; pass a named function".to_owned();
        return found.push(file, call, message);
    };
    let message = format!("{target} runs on a thread and is not in the allow table");
    found.push_named(file, call, &target, message);
}

fn written(ast: &Ast, node: NodeId) -> Option<String> {
    let mut parts = Vec::new();
    let mut next = node;
    while let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(next) {
        parts.push(ast.identifier(*attr));
        next = *value;
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(next) else {
        return None;
    };
    parts.push(ast.identifier(*id));
    parts.reverse();
    Some(parts.join("."))
}

fn check_test_clients(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file
        .ast
        .of_kinds(&[NodeType::Import, NodeType::ImportFrom, NodeType::Attribute])
    {
        if names_test_client(file, node) {
            found.push(file, node, TEST_CLIENT.to_owned());
        }
    }
}

fn names_test_client(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let is_client = |name: &str| TEST_CLIENTS.contains(&name);
    let kind = ast.kind(node);
    if let NodeKind::Stmt(Stmt::Import { names }) = kind {
        return aliases(ast, *names).any(|name| is_client(&name));
    }
    if let NodeKind::Stmt(Stmt::ImportFrom { module, names, .. }) = kind {
        return module.is_some_and(|module| {
            let module = ast.identifier(module);
            is_client(&module)
                || aliases(ast, *names).any(|name| is_client(&format!("{module}.{name}")))
        });
    }
    matches!(kind, NodeKind::Expr(Expr::Attribute { .. }))
        && qualified(file, node).iter().any(|name| is_client(name))
}

fn aliases(ast: &Ast, names: NodeList) -> impl Iterator<Item = Cow<'_, str>> {
    ast.list(names).iter().filter_map(|alias| {
        let NodeKind::Alias(alias) = ast.kind(*alias) else {
            return None;
        };
        Some(ast.identifier(alias.name))
    })
}
