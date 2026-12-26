use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, reached_binding, seen_name, typed_bindings};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const FUNCTIONS: &[(&str, usize)] = &[
    ("os.umask", 0),
    ("os.chmod", 1),
    ("os.fchmod", 1),
    ("os.lchmod", 1),
    ("os.mkdir", 1),
    ("os.makedirs", 1),
    ("os.mkfifo", 1),
    ("os.mknod", 1),
    ("os.open", 2),
    ("dbm.open", 2),
    ("dbm.gnu.open", 2),
    ("dbm.ndbm.open", 2),
];

const PATHS: &[&str] = &["pathlib.Path", "pathlib.PosixPath", "pathlib.WindowsPath"];
const METHODS: &[&str] = &["chmod", "lchmod", "mkdir", "touch"];

pub(super) const NON_OCTAL_PERMISSIONS: Rule = Rule {
    name: "non-octal-permissions",
    summary: "a permission mode not written in octal",
    advice: "write the mode as an octal literal, such as 0o644",
    origin: Origin::Ruff("RUF064"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if call.args.is_empty() && call.keywords.is_empty() {
            continue;
        }
        let method = path_method(file, site, call);
        if let Some(mode) = function_mode(file, site, call).or_else(|| method_mode(call, method)) {
            check_mode(file, site, mode, found);
        }
        if let Some(mode) = parent_mode(file, site, call, method) {
            check_mode(file, site, mode, found);
        }
    }
}

fn function_mode(file: &FileContext<'_>, site: Site<'_>, call: Call<'_>) -> Option<NodeId> {
    let name = seen_name::callee(file, site)?;
    let (_, position) = FUNCTIONS.iter().find(|(path, _)| name.is(path))?;
    call.argument("mode", *position)
}

fn path_method(file: &FileContext<'_>, site: Site<'_>, call: Call<'_>) -> Option<&'static str> {
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return None;
    };
    let attribute = site.ast.identifier(*attr);
    let method = METHODS.iter().find(|method| **method == attribute)?;
    let name = if let NodeKind::Expr(Expr::Call { func, .. }) = site.ast.kind(*value) {
        seen_name::qualified_name(file, site.place(*func))?
    } else {
        let found = reached_binding::resolve(file, site.place(*value))?;
        let assigned = typed_bindings::value_of(file, file.semantic.binding(found.id))?;
        let NodeKind::Expr(Expr::Call { func, .. }) = file.ast.kind(assigned) else {
            return None;
        };
        seen_name::qualified_name(file, Place::file(*func))?
    };
    PATHS.iter().any(|path| name.is(path)).then_some(*method)
}

fn method_mode(call: Call<'_>, method: Option<&str>) -> Option<NodeId> {
    method?;
    call.argument("mode", 0)
}

fn parent_mode(
    file: &FileContext<'_>,
    site: Site<'_>,
    call: Call<'_>,
    method: Option<&str>,
) -> Option<NodeId> {
    let (_, value) = call.keyword("parent_mode")?;
    let is_method = method == Some("mkdir");
    (is_method || seen_name::callee(file, site).is_some_and(|name| name.is("os.makedirs")))
        .then_some(value)
}

fn check_mode(file: &FileContext<'_>, site: Site<'_>, mode: NodeId, found: &mut Diagnostics) {
    if constant_values::integer(site.ast, mode).is_none() {
        return;
    }
    let text = site.ast.text(site.ast.range(mode));
    if text.starts_with("0o") || text.starts_with("0O") || text == "0" {
        return;
    }
    found.push_range(&file.place, site.range(mode), "non-octal mode".to_owned());
}
