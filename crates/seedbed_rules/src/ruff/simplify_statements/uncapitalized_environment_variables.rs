use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::{BindingKind, Import};

use crate::diagnostic::Diagnostics;
use crate::ruff::called;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const UNCAPITALIZED_ENVIRONMENT_VARIABLES: Rule = Rule {
    name: "uncapitalized-environment-variables",
    summary: "an environment variable name in lower case",
    advice: "write the name in capitals",
    origin: Origin::Ruff("SIM112"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut imports_os = None;
    let calls = sites::of_kind(file, NodeType::Call);
    for site in sites::of_kind(file, NodeType::Subscript).chain(calls) {
        let Some((name, capitals)) = lower_case(site.ast, site.node) else {
            continue;
        };
        if !*imports_os.get_or_insert_with(|| has_imported_os(file))
            || !reads_environment(file, site)
        {
            continue;
        }
        let message = format!("name the environment variable `{capitals}` in capitals");
        found.push_range(&file.place, site.range(name), message);
    }
}

fn lower_case(ast: &Ast, node: NodeId) -> Option<(NodeId, String)> {
    let kind = ast.kind(node);
    let name = if let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = kind {
        is_os_environ(ast, *value).then_some(*slice)?
    } else if let NodeKind::Expr(Expr::Call { args, .. }) = kind {
        ast.list(*args).first().copied()?
    } else {
        return None;
    };
    if !matches!(ast.kind(name), NodeKind::Expr(Expr::Constant { .. })) {
        return None;
    }
    let Some(Constant::Text(text)) = ast.constant(name) else {
        return None;
    };
    let is_allowed = matches!(&*text, "https_proxy" | "http_proxy" | "no_proxy");
    let capitals = text.to_ascii_uppercase();
    (!is_allowed && capitals != *text).then_some((name, capitals))
}

fn is_os_environ(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(node) else {
        return false;
    };
    ast.identifier(*attr) == "environ"
        && matches!(
            ast.kind(*value),
            NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "os"
        )
}

fn reads_environment(file: &FileContext<'_>, site: Site<'_>) -> bool {
    let NodeKind::Expr(Expr::Call { func, .. }) = site.ast.kind(site.node) else {
        return true;
    };
    if site.quoted.is_none() {
        return called::path(file, site.node)
            .is_some_and(|path| matches!(path.as_str(), "os.environ.get" | "os.getenv"));
    }
    file.semantic
        .qualified_name(file.ast, site.place(*func))
        .is_some_and(|name| name.is("os.environ.get") || name.is("os.getenv"))
}

fn has_imported_os(file: &FileContext<'_>) -> bool {
    file.semantic.bindings().any(|(_, binding)| {
        let BindingKind::Import(id) = binding.kind else {
            return false;
        };
        let path = match file.semantic.import(id) {
            Import::Module { path, .. } => Some(path),
            Import::Member {
                level: 0, module, ..
            } => module.as_ref(),
            Import::Member { .. } => None,
        };
        path.is_some_and(|path| path.split('.').next() == Some("os"))
    })
}
