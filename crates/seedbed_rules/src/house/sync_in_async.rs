use std::borrow::Cow;
use std::collections::HashSet;

use seedbed_project::Role;
use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::{Ast, Field};
use seedbed_python_semantic::{Place, Root};

use crate::diagnostic::Diagnostics;
use crate::house::annotation::last_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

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
    summary: "a blocking call in async code, a thread bridge or TestClient in a test",
    advice: "await an async driver; a thread is only for work with no async form, listed in the allow table",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if file.place.role == Role::Test {
        return check_test_clients(file, found);
    }
    let blocked = async_nodes(file.ast);
    for node in file.ast.nodes() {
        let NodeKind::Expr(Expr::Call { func, args, .. }) = file.ast.kind(node) else {
            continue;
        };
        let names = qualified(file, *func);
        if blocked.contains(&node.0) {
            check_blocking(file, node, &names, found);
        }
        check_bridge(file, node, *func, &names, found);
        if is_named(file.ast, *func, &names, "to_thread") {
            check_thread(file, node, file.ast.list(*args).first().copied(), found);
        }
    }
}

fn async_nodes(ast: &Ast) -> HashSet<u32> {
    let mut found = HashSet::new();
    let mut waiting = vec![(ast.root(), false)];
    while let Some((parent, inside)) = waiting.pop() {
        for child in ast.children(parent) {
            let inside = runs_async(ast, parent, child).unwrap_or(inside);
            if inside {
                found.insert(child.0);
            }
            waiting.push((child, inside));
        }
    }
    found
}

fn runs_async(ast: &Ast, parent: NodeId, child: NodeId) -> Option<bool> {
    if ast.field(child) != Some(Field::Body) {
        return None;
    }
    let kind = ast.kind(parent);
    if matches!(kind, NodeKind::Stmt(Stmt::AsyncFunctionDef { .. })) {
        return Some(true);
    }
    let is_sync = matches!(
        kind,
        NodeKind::Stmt(Stmt::FunctionDef { .. }) | NodeKind::Expr(Expr::Lambda { .. })
    );
    is_sync.then_some(false)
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
        let message = format!("{shown} is synchronous; use {replacement}");
        found.push(file, call, message);
    }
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
        let message = format!(
            "{bridge} is a thread bridge; use {THREAD} and list the function in the allow table"
        );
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
    for node in file.ast.nodes() {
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
