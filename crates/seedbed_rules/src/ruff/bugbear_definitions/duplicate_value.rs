use std::borrow::Cow;
use std::collections::HashMap;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, Integer, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const EXACT: f64 = 18_446_744_073_709_551_616.0;

pub(super) const DUPLICATE_VALUE: Rule = Rule {
    name: "duplicate-value",
    summary: "a set literal that holds the same value twice",
    advice: "keep one of the equal items",
    origin: Origin::Ruff("B033"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(PartialEq, Eq, Hash)]
enum Value<'ast> {
    Real(Real),
    Imaginary(Real),
    Big(Integer),
    Text(Cow<'ast, str>),
    Bytes(Vec<u8>),
    None,
    Ellipsis,
}

#[derive(PartialEq, Eq, Hash)]
enum Real {
    Whole(u64),
    Other(u64),
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Set) {
        check_set(file, site, found);
    }
}

fn check_set(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let NodeKind::Expr(Expr::Set { elts }) = ast.kind(site.node) else {
        return;
    };
    let mut seen: HashMap<Value<'_>, NodeId> = HashMap::new();
    for element in ast.list(*elts) {
        let Some(value) = value(ast, *element) else {
            continue;
        };
        if let Some(existing) = seen.insert(value, *element) {
            let written = ast.text(ast.range(*element));
            let before = ast.text(ast.range(existing));
            let message = if written == before {
                format!("sets should not contain duplicate item `{written}`")
            } else {
                format!("`{before}` and `{written}` have the same value")
            };
            found.push_range(&file.place, site.range(*element), message);
        }
    }
}

fn value(ast: &Ast, node: NodeId) -> Option<Value<'_>> {
    if !matches!(ast.kind(node), NodeKind::Expr(Expr::Constant { .. })) {
        return None;
    }
    Some(match ast.constant(node)? {
        Constant::Text(text) => Value::Text(text),
        Constant::Bytes(bytes) => Value::Bytes(bytes),
        Constant::Integer(integer) => match integer.small() {
            Some(small) => Value::Real(Real::Whole(small)),
            None => Value::Big(integer),
        },
        Constant::Float(float) => Value::Real(real(float)),
        Constant::Imaginary(float) => imaginary(float),
        Constant::Bool(value) => Value::Real(Real::Whole(u64::from(value))),
        Constant::None => Value::None,
        Constant::Ellipsis => Value::Ellipsis,
    })
}

fn imaginary(float: f64) -> Value<'static> {
    let real = real(float);
    if matches!(real, Real::Whole(0)) {
        return Value::Real(real);
    }
    Value::Imaginary(real)
}

fn real(float: f64) -> Real {
    let is_whole = float.is_finite() && (0.0..EXACT).contains(&float) && float.fract() == 0.0;
    match format!("{float:.0}").parse() {
        Ok(whole) if is_whole => Real::Whole(whole),
        Ok(_) | Err(_) => Real::Other(float.to_bits()),
    }
}
