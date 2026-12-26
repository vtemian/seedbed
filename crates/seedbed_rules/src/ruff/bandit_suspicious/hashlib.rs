use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Root;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, own_names, seen_module};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const HASHLIB_INSECURE_HASH_FUNCTION: Rule = Rule {
    name: "hashlib-insecure-hash-function",
    summary: "a broken hash function used for security",
    advice: "use SHA-256 or pass usedforsecurity=False",
    origin: Origin::Ruff("S324"),
    exempt_roles: &[],
    check: Check::File(check),
};

const WEAK: [&str; 4] = ["md4", "md5", "sha", "sha1"];

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(name) = own_names::callee(file, site).filter(|name| name.root == Root::Absolute)
        else {
            continue;
        };
        let Some((library, function)) = name.path.split_once('.') else {
            continue;
        };
        let is_hashlib = library == "hashlib" && (function == "new" || WEAK.contains(&function));
        let is_crypt = library == "crypt" && matches!(function, "crypt" | "mksalt");
        if !(is_hashlib || is_crypt) {
            continue;
        }
        if !(seen_module::is_seen(file, site, "hashlib")
            || seen_module::is_seen(file, site, "crypt"))
        {
            continue;
        }
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let weak = if is_crypt {
            weak_method(file, site, call, function)
        } else {
            weak_hash(site, call, function)
        };
        if let Some((node, used)) = weak {
            let message =
                format!("probable use of insecure hash functions in `{library}`: `{used}`");
            found.push_range(&file.place, site.range(node), message);
        }
    }
}

fn weak_hash(site: Site<'_>, call: Call<'_>, function: &str) -> Option<(NodeId, String)> {
    let is_off = call
        .keyword("usedforsecurity")
        .is_some_and(|(_, value)| is_false(site.ast, value));
    if is_off {
        return None;
    }
    if function != "new" {
        return Some((call.func, function.to_owned()));
    }
    let name = call.argument("name", 0)?;
    let text = constant_values::text(site.ast, name)?;
    WEAK.contains(&text.to_ascii_lowercase().as_str())
        .then(|| (name, text.into_owned()))
}

fn weak_method(
    file: &FileContext<'_>,
    site: Site<'_>,
    call: Call<'_>,
    function: &str,
) -> Option<(NodeId, String)> {
    let (name, position) = if function == "crypt" {
        ("salt", 1)
    } else {
        ("method", 0)
    };
    let method = call.argument(name, position)?;
    let found = site.name(file, method)?;
    let is_weak = ["METHOD_CRYPT", "METHOD_MD5", "METHOD_BLOWFISH"]
        .iter()
        .any(|weak| found.path.strip_prefix("crypt.") == Some(*weak));
    (is_weak && found.root == Root::Absolute).then_some((method, found.path))
}

fn is_false(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::False)
    )
}
