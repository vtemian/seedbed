use seedbed_python::{Expr, NodeId, NodeKind};

use crate::ruff::bandit_config::calls::{Code, Matches, Target};
use crate::ruff::bandit_config::network::written_name;
use crate::ruff::{constant_values, seen_name};

const SAFE_LOADERS: [&str; 5] = [
    "yaml.SafeLoader",
    "yaml.CSafeLoader",
    "yaml.loader.SafeLoader",
    "yaml.loader.CSafeLoader",
    "yaml.cyaml.CSafeLoader",
];

const WEAK_CURVES: [&str; 3] = ["SECP192R1", "SECT163K1", "SECT163R2"];

fn resolved(target: Target<'_, '_>, node: NodeId) -> Option<String> {
    seen_name::qualified_name(target.file, target.site.place(node)).map(|name| name.path)
}

pub(super) fn yaml_load(target: Target<'_, '_>, function: &str, matches: &mut Matches) {
    if function != "load" {
        return;
    }
    let Target { site, call, .. } = target;
    let Some(loader) = call.argument("Loader", 1) else {
        let message = "probable use of unsafe `yaml.load`; use `yaml.safe_load`";
        matches.add(Code::Yaml, site.range(call.func), message);
        return;
    };
    if resolved(target, loader).is_some_and(|path| SAFE_LOADERS.contains(&path.as_str())) {
        return;
    }
    let written = written_name(site.ast, loader).map(|name| site.ast.identifier(name));
    let message = match written {
        Some(name) => {
            format!("probable use of unsafe loader `{name}` with `yaml.load`; use `yaml.safe_load`")
        }
        None => "probable use of unsafe `yaml.load`; use `yaml.safe_load`".to_owned(),
    };
    matches.add(Code::Yaml, site.range(loader), message);
}

pub(super) fn weak_key(target: Target<'_, '_>, path: &str, matches: &mut Matches) {
    let parts: Vec<&str> = path.split('.').collect();
    match parts.as_slice() {
        [
            "cryptography",
            "hazmat",
            "primitives",
            "asymmetric",
            family,
            "generate_private_key",
        ] => match *family {
            "dsa" => short_key(target, "DSA", "key_size", 0, matches),
            "rsa" => short_key(target, "RSA", "key_size", 1, matches),
            "ec" => weak_curve(target, matches),
            _ => {}
        },
        [
            "Crypto" | "Cryptodome",
            "PublicKey",
            family @ ("DSA" | "RSA"),
            "generate",
        ] => {
            short_key(target, family, "bits", 0, matches);
        }
        _ => {}
    }
}

fn short_key(
    target: Target<'_, '_>,
    family: &str,
    name: &str,
    position: usize,
    matches: &mut Matches,
) {
    let Some(size) = target.call.argument(name, position) else {
        return;
    };
    let is_short = constant_values::integer(target.site.ast, size)
        .and_then(|value| value.small())
        .is_some_and(|value| value < 2048);
    if is_short {
        let message = format!("{family} key sizes below 2048 bits are considered breakable");
        matches.add(Code::WeakKey, target.site.range(size), message);
    }
}

fn weak_curve(target: Target<'_, '_>, matches: &mut Matches) {
    let Some(curve) = target.call.argument("curve", 0) else {
        return;
    };
    let ast = target.site.ast;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(curve) else {
        return;
    };
    let is_weak = WEAK_CURVES.contains(&&*ast.identifier(*attr));
    let is_curve = || {
        resolved(target, *value)
            .is_some_and(|path| path == "cryptography.hazmat.primitives.asymmetric.ec")
    };
    if is_weak && is_curve() {
        let message = "EC key sizes below 224 bits are considered breakable";
        matches.add(Code::WeakKey, target.site.range(curve), message);
    }
}
