use seedbed_project::Role;
use seedbed_python::{Expr, ExprContext, NodeId, NodeKind, NodeList, Stmt};
use seedbed_python_ast::{Constant, NodeType};
use seedbed_python_semantic::{Place, QualifiedName, Root};

use crate::diagnostic::Diagnostics;
use crate::house::reporting::{on_one_line, report};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const EXEMPT: &str = "AUTH_USER_MODEL";
const READ: &str = "settings read at import time; read it inside the function that needs it";
const CALLED: &str = "settings() called at import time; call it inside a function body";

pub(crate) const IMPORT_TIME_CONFIG: Rule = Rule {
    name: "import-time-config",
    summary: "project settings read while a module is imported",
    advice: "read the setting inside the function that needs it",
    origin: Origin::House,
    exempt_roles: &[Role::Test, Role::Script, Role::Migration],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let Some(accessor) = &file.config.settings else {
        return;
    };
    for node in file.ast.of_kinds(&[NodeType::Attribute, NodeType::Call]) {
        let Some(message) = read(file, accessor, node) else {
            continue;
        };
        if file.semantic.runs_on_import(Place::file(node)) {
            let shown = on_one_line(file.ast, node);
            report(found, file, node, format!("{shown}: {message}"));
        }
    }
}

fn read(file: &FileContext<'_>, accessor: &str, node: NodeId) -> Option<&'static str> {
    match file.ast.kind(node) {
        NodeKind::Expr(Expr::Attribute { value, attr, ctx }) => {
            let read = is_read(file, node, *ctx)
                && file.ast.identifier(*attr) != EXEMPT
                && is_named(file, *value, accessor);
            read.then_some(READ)
        }
        NodeKind::Expr(Expr::Call { func, args, .. }) => {
            if is_named(file, *func, accessor) {
                return Some(CALLED);
            }
            reads_by_getattr(file, accessor, *func, *args).then_some(READ)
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
        | NodeKind::MatchCase(_) => None,
    }
}

fn is_read(file: &FileContext<'_>, node: NodeId, context: ExprContext) -> bool {
    let augmented = || {
        file.ast.parent(node).is_some_and(|parent| {
            matches!(
                file.ast.kind(parent),
                NodeKind::Stmt(Stmt::AugAssign { .. })
            )
        })
    };
    matches!(context, ExprContext::Load) || augmented()
}

fn is_named(file: &FileContext<'_>, node: NodeId, path: &str) -> bool {
    may_spell(file, node, path)
        && file
            .semantic
            .qualified_name(file.ast, Place::file(node))
            .is_some_and(|name| is_at(file, &name, path))
}

fn is_at(file: &FileContext<'_>, name: &QualifiedName, path: &str) -> bool {
    match name.root {
        Root::Relative(level) => file
            .module
            .and_then(|module| module.resolve(level, Some(&name.path)))
            .is_some_and(|resolved| resolved == path),
        Root::Absolute | Root::Local => name.is(path),
    }
}

fn may_spell(file: &FileContext<'_>, node: NodeId, path: &str) -> bool {
    let mut node = node;
    for _ in path.split('.') {
        let NodeKind::Expr(Expr::Attribute { value, .. }) = file.ast.kind(node) else {
            return true;
        };
        node = *value;
    }
    false
}

fn reads_by_getattr(file: &FileContext<'_>, accessor: &str, func: NodeId, args: NodeList) -> bool {
    let [target, rest @ ..] = file.ast.list(args) else {
        return false;
    };
    let exempt = rest.first().is_some_and(
        |name| matches!(file.ast.constant(*name), Some(Constant::Text(text)) if text == EXEMPT),
    );
    !exempt && is_named(file, func, "builtins.getattr") && is_named(file, *target, accessor)
}
