use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, QualifiedName};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const MULTIPLE_IMPORTS_ON_ONE_LINE: Rule = Rule {
    name: "multiple-imports-on-one-line",
    summary: "one import statement that imports several modules",
    advice: "import each on its own line",
    origin: Origin::Ruff("E401"),
    exempt_roles: &[],
    check: Check::File(several),
};

pub(super) const MODULE_IMPORT_NOT_AT_TOP_OF_FILE: Rule = Rule {
    name: "module-import-not-at-top-of-file",
    summary: "an import after other code at module level",
    advice: "move it to the top",
    origin: Origin::Ruff("E402"),
    exempt_roles: &[],
    check: Check::File(late),
};

const PATH_CHANGES: [&str; 8] = [
    "sys.path.append",
    "sys.path.insert",
    "sys.path.extend",
    "sys.path.remove",
    "sys.path.pop",
    "sys.path.clear",
    "sys.path.reverse",
    "sys.path.sort",
];
const ENVIRONMENT_CHANGES: [&str; 7] = [
    "os.putenv",
    "os.unsetenv",
    "os.environ.update",
    "os.environ.pop",
    "os.environ.clear",
    "os.environ.setdefault",
    "os.environ.popitem",
];
const SETUP_CALLS: [&str; 3] = ["matplotlib.use", "pytest.importorskip", "site.addsitedir"];

fn several(file: &FileContext<'_>, found: &mut Diagnostics) {
    for import in file.ast.of_kind(NodeType::Import) {
        if let NodeKind::Stmt(Stmt::Import { names }) = file.ast.kind(import)
            && names.len > 1
        {
            let message = "multiple imports on one line".to_owned();
            found.push(file, import, message);
        }
    }
}

fn late(file: &FileContext<'_>, found: &mut Diagnostics) {
    let mut docstring_possible = true;
    let mut past_the_top = false;
    for statement in file.ast.children(file.ast.root()) {
        let kind = file.ast.kind(statement);
        if matches!(
            kind,
            NodeKind::Stmt(Stmt::Import { .. } | Stmt::ImportFrom { .. })
        ) {
            if past_the_top {
                let message = "module level import not at top of file".to_owned();
                found.push(file, statement, message);
            }
        } else if !(docstring_possible && is_string(file.ast, statement)) {
            past_the_top = past_the_top || !keeps_the_top(file, statement);
        }
        docstring_possible = false;
    }
}

fn is_string(ast: &Ast, statement: NodeId) -> bool {
    let NodeKind::Stmt(Stmt::Expr { value }) = ast.kind(statement) else {
        return false;
    };
    matches!(
        ast.kind(*value),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::Str)
    )
}

fn keeps_the_top(file: &FileContext<'_>, statement: NodeId) -> bool {
    match file.ast.kind(statement) {
        NodeKind::Stmt(
            Stmt::If { .. }
            | Stmt::With { .. }
            | Stmt::Match { .. }
            | Stmt::Try { .. }
            | Stmt::TryStar { .. }
            | Stmt::AsyncWith { .. },
        ) => true,
        NodeKind::Stmt(Stmt::Expr { value }) => is_setup_call(file, *value),
        NodeKind::Stmt(Stmt::Assign { targets, .. }) => {
            let targets = file.ast.list(*targets);
            matches!(targets, [only] if is_dunder(file.ast, *only))
                || targets
                    .iter()
                    .any(|target| names(file, *target, "os.environ"))
        }
        NodeKind::Stmt(Stmt::AnnAssign { target, .. }) => {
            is_dunder(file.ast, *target) || names(file, *target, "os.environ")
        }
        NodeKind::Stmt(Stmt::AugAssign { target, .. }) => {
            names(file, *target, "sys.path") || names(file, *target, "os.environ")
        }
        NodeKind::Stmt(Stmt::Delete { targets }) => {
            let mut targets = file.ast.list(*targets).iter();
            targets.any(|target| names(file, *target, "os.environ"))
        }
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => false,
    }
}

fn is_dunder(ast: &Ast, target: NodeId) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return false;
    };
    let name = &*ast.identifier(*id);
    name.starts_with("__") && name.ends_with("__")
}

fn is_setup_call(file: &FileContext<'_>, value: NodeId) -> bool {
    if !matches!(file.ast.kind(value), NodeKind::Expr(Expr::Call { .. })) {
        return false;
    }
    file.semantic.callee(file.ast, value).is_some_and(|callee| {
        let known = PATH_CHANGES.iter().chain(&ENVIRONMENT_CHANGES);
        known.chain(&SETUP_CALLS).any(|path| callee.is(path))
    })
}

fn names(file: &FileContext<'_>, target: NodeId, path: &str) -> bool {
    let node = match file.ast.kind(target) {
        NodeKind::Expr(Expr::Subscript { value, .. }) => *value,
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::ExceptHandler(_)
        | NodeKind::Arguments(_)
        | NodeKind::Arg(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => target,
    };
    let place = Place { quoted: None, node };
    let named: Option<QualifiedName> = file.semantic.qualified_name(file.ast, place);
    named.is_some_and(|name| name.is(path))
}
