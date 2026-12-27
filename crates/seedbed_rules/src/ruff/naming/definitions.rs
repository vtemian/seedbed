use seedbed_python::{Expr, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{Place, ScopeKind};

use super::casing::{is_ignored, is_lowercase};
use crate::diagnostic::Diagnostics;
use crate::ruff::class_bases::{self, Kin};
use crate::ruff::naming::arguments::{enclosing_kind, is_decorated_as};
use crate::ruff::seen_name::{self, When};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const FUNCTIONS: [NodeType; 2] = [NodeType::FunctionDef, NodeType::AsyncFunctionDef];
const VISITORS: [&str; 2] = ["ast.NodeVisitor", "ast.NodeTransformer"];
const HANDLERS: [&str; 3] = [
    "http.server.BaseHTTPRequestHandler",
    "http.server.CGIHTTPRequestHandler",
    "http.server.SimpleHTTPRequestHandler",
];

pub(super) const INVALID_CLASS_NAME: Rule = Rule {
    name: "invalid-class-name",
    summary: "a class name that is not CapWords",
    advice: "write the name in CapWords",
    origin: Origin::Ruff("N801"),
    exempt_roles: &[],
    check: Check::File(class_names),
};

pub(super) const INVALID_FUNCTION_NAME: Rule = Rule {
    name: "invalid-function-name",
    summary: "a function name that is not lower case",
    advice: "write the name in snake_case",
    origin: Origin::Ruff("N802"),
    exempt_roles: &[],
    check: Check::File(function_names),
};

pub(super) const DUNDER_FUNCTION_NAME: Rule = Rule {
    name: "dunder-function-name",
    summary: "a function named like a dunder method",
    advice: "drop the double underscores",
    origin: Origin::Ruff("N807"),
    exempt_roles: &[],
    check: Check::File(dunder_names),
};

pub(super) const ERROR_SUFFIX_ON_EXCEPTION_NAME: Rule = Rule {
    name: "error-suffix-on-exception-name",
    summary: "an exception class without the Error suffix",
    advice: "end the name with Error",
    origin: Origin::Ruff("N818"),
    exempt_roles: &[],
    check: Check::File(exception_names),
};

struct Named<'file> {
    node: NodeId,
    range: TextRange,
    name: std::borrow::Cow<'file, str>,
}

fn functions<'file>(file: &FileContext<'file>) -> impl Iterator<Item = Named<'file>> {
    let ast = file.ast;
    ast.of_kinds(&FUNCTIONS).filter_map(move |node| {
        let NodeKind::Stmt(Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. }) =
            ast.kind(node)
        else {
            return None;
        };
        Some(Named {
            node,
            range: *name,
            name: ast.identifier(*name),
        })
    })
}

fn class_names(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = file.ast.kind(class) else {
            continue;
        };
        let written = file.ast.identifier(*name);
        let stripped = written.trim_start_matches('_');
        if (!stripped.starts_with(char::is_uppercase) || stripped.contains('_'))
            && !is_ignored(&written)
        {
            let message = format!("class name `{written}` should use CapWords");
            found.push_range(&file.place, *name, message);
        }
    }
}

fn function_names(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in functions(file) {
        let name = &function.name;
        if is_lowercase(name)
            || is_ignored(name)
            || is_decorated_as(file, function.node, &["override", "overload"])
            || overrides_by_base(file, &function)
        {
            continue;
        }
        let message = format!("function name `{name}` should be lowercase");
        found.push_range(&file.place, function.range, message);
    }
}

fn overrides_by_base(file: &FileContext<'_>, function: &Named<'_>) -> bool {
    let (kin, bases): (Kin, &[&str]) = if function.name.starts_with("visit_") {
        (Kin::Visitor, &VISITORS)
    } else if function.name.starts_with("do_") {
        (Kin::Handler, &HANDLERS)
    } else {
        return false;
    };
    let Some(class) = file.ast.parent(function.node) else {
        return false;
    };
    let search = (class, When::After(function.node), kin);
    class_bases::any_base(file, search, |base, when| {
        seen_name::qualified_name(file, Place::file(base))
            .is_some_and(|name| bases.iter().any(|path| name.is(path)))
            || is_own_class(file, (base, when), bases)
    })
}

fn is_own_class(file: &FileContext<'_>, (base, when): (NodeId, When), paths: &[&str]) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(base) else {
        return false;
    };
    let Some(module) = file.module else {
        return false;
    };
    let name = file.ast.identifier(*id);
    paths.iter().any(|path| {
        path.rsplit_once('.')
            .is_some_and(|(owner, member)| owner == module.name && member == name)
    }) && class_bases::local_class(file, base, when).is_some()
}

fn dunder_names(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in functions(file) {
        let name = &function.name;
        if !(name.starts_with("__") && name.ends_with("__")) || is_ignored(name) {
            continue;
        }
        let scope = enclosing_kind(file, Place::file(function.node));
        let is_module_hook = matches!(name.as_ref(), "__getattr__" | "__dir__");
        if scope == Some(ScopeKind::Class) || scope == Some(ScopeKind::Module) && is_module_hook {
            continue;
        }
        let message = format!("function name `{name}` should not start and end with `__`");
        found.push_range(&file.place, function.range, message);
    }
}

fn exception_names(file: &FileContext<'_>, found: &mut Diagnostics) {
    let ast = file.ast;
    for class in ast.of_kind(NodeType::ClassDef) {
        let NodeKind::Stmt(Stmt::ClassDef { name, bases, .. }) = ast.kind(class) else {
            continue;
        };
        if ast.identifier(*name).ends_with("Error") {
            continue;
        }
        let is_exception = ast.list(*bases).iter().any(|base| {
            let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*base) else {
                return false;
            };
            let base = ast.identifier(*id);
            base == "Exception" || base.ends_with("Error")
        });
        let written = ast.identifier(*name);
        if is_exception && !written.ends_with("Error") && !is_ignored(&written) {
            let message = format!("exception name `{written}` should end with `Error`");
            found.push_range(&file.place, *name, message);
        }
    }
}
