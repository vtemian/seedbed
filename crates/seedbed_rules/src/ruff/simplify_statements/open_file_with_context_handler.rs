use std::borrow::Cow;

use seedbed_python::{Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, Root, ScopeKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::sites::{self, Site};
use crate::ruff::{called, own_names};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const OPEN_FILE_WITH_CONTEXT_HANDLER: Rule = Rule {
    name: "open-file-with-context-handler",
    summary: "a file opened outside a with statement",
    advice: "open it in a with statement",
    origin: Origin::Ruff("SIM115"),
    exempt_roles: &[],
    check: Check::File(check),
};

const OPENERS: &[&str] = &[
    "builtins.open",
    "bz2.open",
    "codecs.open",
    "dbm.open",
    "dbm.gnu.open",
    "dbm.ndbm.open",
    "dbm.dumb.open",
    "dbm.sqlite3.open",
    "gzip.open",
    "tarfile.open",
    "shelve.open",
    "tokenize.open",
    "wave.open",
    "fileinput.FileInput",
    "fileinput.input",
    "io.open",
    "io.open_code",
    "lzma.LZMAFile",
    "lzma.open",
    "tarfile.TarFile.taropen",
    "tempfile.TemporaryFile",
    "tempfile.NamedTemporaryFile",
    "tempfile.SpooledTemporaryFile",
];

const OPENING_METHODS: &[(&str, &[&str])] = &[
    ("pathlib.Path", &["open"]),
    ("zipfile.ZipFile", &["open"]),
    ("lzma.LZMAFile", &["open"]),
    (
        "tarfile.TarFile",
        &["open", "taropen", "gzopen", "bz2open", "xzopen"],
    ),
];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if is_open_call(file, site, call.func) && !is_managed(file, site) {
            let message = "open the file in a with statement";
            found.push_range(&file.place, site.range(call.func), message.to_owned());
        }
    }
}

fn path(file: &FileContext<'_>, site: Site<'_>, call: NodeId) -> Option<String> {
    let func = call_arguments::call(site.ast, call)?.func;
    let name = own_names::name_of(file, site, func)?;
    (name.root == Root::Absolute).then_some(name.path)
}

fn is_open_call(file: &FileContext<'_>, site: Site<'_>, func: NodeId) -> bool {
    let ast = site.ast;
    if let Some(path) = path(file, site, site.node) {
        return OPENERS.contains(&path.as_str());
    }
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(func) else {
        return false;
    };
    let attr = &*ast.identifier(*attr);
    if !matches!(attr, "open" | "taropen" | "gzopen" | "bz2open" | "xzopen")
        || !matches!(ast.kind(*value), NodeKind::Expr(Expr::Call { .. }))
    {
        return false;
    }
    path(file, site, *value).is_some_and(|path| {
        OPENING_METHODS
            .iter()
            .any(|(opener, methods)| *opener == path && methods.contains(&attr))
    })
}

fn is_managed(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let ast = file.ast;
    let node = site
        .quoted
        .map_or(site.node, |quoted| file.semantic.quoted_root(quoted));
    let statement = ast.enclosing_statement(node).map(|at| ast.kind(at));
    matches!(
        statement,
        Some(NodeKind::Stmt(
            Stmt::With { .. } | Stmt::AsyncWith { .. } | Stmt::Return { .. }
        ))
    ) || is_closed_at_once(site.ast, site.node)
        || is_entered(file, node)
        || is_in_enter(file, node)
}

fn expression_parent(ast: &Ast, node: NodeId) -> Option<NodeId> {
    let mut parent = ast.parent(node)?;
    while matches!(ast.kind(parent), NodeKind::Keyword(_)) {
        parent = ast.parent(parent)?;
    }
    matches!(ast.kind(parent), NodeKind::Expr(_)).then_some(parent)
}

fn is_closed_at_once(ast: &Ast, node: NodeId) -> bool {
    let grandparent = expression_parent(ast, node).and_then(|at| expression_parent(ast, at));
    let Some(NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    })) = grandparent.map(|at| ast.kind(at))
    else {
        return false;
    };
    args.len == 0
        && keywords.len == 0
        && matches!(
            ast.kind(*func),
            NodeKind::Expr(Expr::Attribute { attr, .. }) if ast.identifier(*attr) == "close"
        )
}

fn method_of(ast: &Ast, node: NodeId) -> Option<(NodeId, Cow<'_, str>)> {
    let NodeKind::Expr(Expr::Call { func, .. }) = ast.kind(node) else {
        return None;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return None;
    };
    Some((*value, ast.identifier(*attr)))
}

fn is_entered(file: &FileContext<'_>, node: NodeId) -> bool {
    let ast = file.ast;
    let Some(parent) = expression_parent(ast, node) else {
        return false;
    };
    if let Some((value, method)) = method_of(ast, parent) {
        let owner = if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(value) {
            ast.identifier(*id)
        } else {
            Cow::Borrowed("")
        };
        if matches!(
            (&*owner, &*method),
            ("cls", "enterClassContext") | ("self", "enterContext" | "enterAsyncContext")
        ) {
            return true;
        }
        if method == "enter_context" {
            return is_within(file, node, "contextlib.ExitStack");
        }
    }
    let awaited = expression_parent(ast, parent).and_then(|at| {
        let NodeKind::Expr(Expr::Await { value }) = ast.kind(at) else {
            return None;
        };
        method_of(ast, *value)
    });
    awaited.is_some_and(|(_, method)| method == "enter_async_context")
        && is_within(file, node, "contextlib.AsyncExitStack")
}

fn is_within(file: &FileContext<'_>, node: NodeId, stack: &str) -> bool {
    let ast = file.ast;
    let mut current = ast.enclosing_statement(node);
    while let Some(statement) = current {
        if let NodeKind::Stmt(Stmt::With { items, .. } | Stmt::AsyncWith { items, .. }) =
            ast.kind(statement)
            && ast
                .list(*items)
                .iter()
                .any(|item| enters(file, *item, stack))
        {
            return true;
        }
        current = ast
            .parent(statement)
            .and_then(|at| ast.enclosing_statement(at));
    }
    false
}

fn enters(file: &FileContext<'_>, item: NodeId, stack: &str) -> bool {
    let NodeKind::WithItem(item) = file.ast.kind(item) else {
        return false;
    };
    matches!(
        file.ast.kind(item.context_expr),
        NodeKind::Expr(Expr::Call { .. })
    ) && called::is(file, item.context_expr, stack)
}

fn is_in_enter(file: &FileContext<'_>, node: NodeId) -> bool {
    let Some(scope) = file.semantic.scope_of(Place::file(node)) else {
        return false;
    };
    let scope = file.semantic.scope(scope);
    scope.kind == ScopeKind::Function
        && file.ast.function_name(scope.place.node).as_deref() == Some("__enter__")
}
