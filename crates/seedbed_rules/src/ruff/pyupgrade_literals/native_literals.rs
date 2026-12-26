use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, TextRange, UnaryOperator};
use seedbed_python_ast::{Ast, Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::seen_name;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NATIVE_LITERALS: Rule = Rule {
    name: "native-literals",
    summary: "a builtin call that a literal can replace",
    advice: "write the literal",
    origin: Origin::Ruff("UP018"),
    exempt_roles: &[],
    check: Check::File(check),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Native {
    Str,
    Bytes,
    Int,
    Float,
    Bool,
    Complex,
}

impl Native {
    fn named(name: &str) -> Option<Self> {
        match name {
            "str" => Some(Self::Str),
            "bytes" => Some(Self::Bytes),
            "int" => Some(Self::Int),
            "float" => Some(Self::Float),
            "bool" => Some(Self::Bool),
            "complex" => Some(Self::Complex),
            _ => None,
        }
    }

    fn of_literal(kind: LiteralKind) -> Option<Self> {
        match kind {
            LiteralKind::Str => Some(Self::Str),
            LiteralKind::Bytes => Some(Self::Bytes),
            LiteralKind::Int => Some(Self::Int),
            LiteralKind::Float => Some(Self::Float),
            LiteralKind::Complex => Some(Self::Complex),
            LiteralKind::True | LiteralKind::False => Some(Self::Bool),
            LiteralKind::None | LiteralKind::Ellipsis => None,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Str => "str",
            Self::Bytes => "bytes",
            Self::Int => "int",
            Self::Float => "float",
            Self::Bool => "bool",
            Self::Complex => "complex",
        }
    }
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let may_import = file.ast.source().contains("builtins");
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if call.args.len() + call.keywords.len() > 1 {
            continue;
        }
        let Some(native) = builtin(file, site, call.func, may_import) else {
            continue;
        };
        if is_replaceable(site.ast, call, native) && !is_in_nested_f_string(site.ast, site.node) {
            let name = native.name();
            let message = format!("unnecessary {name} call, write a literal");
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn written_name(ast: &Ast, func: NodeId) -> Option<TextRange> {
    if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(func) {
        return Some(*id);
    }
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(func) {
        return Some(*attr);
    }
    None
}

fn builtin(
    file: &FileContext<'_>,
    site: Site<'_>,
    func: NodeId,
    may_import: bool,
) -> Option<Native> {
    let written = written_name(site.ast, func)?;
    let is_plain = Native::named(&site.ast.identifier(written)).is_some();
    if !is_plain && !may_import {
        return None;
    }
    let name = seen_name::qualified_name(file, site.place(func))?;
    let plain = name.path.strip_prefix("builtins.")?;
    Native::named(plain).filter(|_| name.is(&name.path))
}

fn is_replaceable(ast: &Ast, call: Call<'_>, native: Native) -> bool {
    let argument = match (call.args, call.keywords) {
        ([], []) => return true,
        ([argument], []) => *argument,
        ([], [keyword]) => {
            let Some((Some(arg), value)) = call_arguments::keyword_parts(ast, *keyword) else {
                return false;
            };
            let arg = ast.identifier(arg);
            let is_redundant = (native == Native::Str && arg == "object")
                || (native == Native::Complex && arg == "real");
            if !is_redundant {
                return false;
            }
            value
        }
        _ => return false,
    };
    literal_type(ast, argument) == Some(native)
}

fn literal_type(ast: &Ast, node: NodeId) -> Option<Native> {
    if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::UAdd | UnaryOperator::USub,
        operand,
    }) = ast.kind(node)
    {
        return constant_type(ast, *operand)
            .filter(|found| matches!(found, Native::Int | Native::Float | Native::Complex));
    }
    constant_type(ast, node)
}

fn constant_type(ast: &Ast, node: NodeId) -> Option<Native> {
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    Native::of_literal(value.kind)
}

fn is_in_nested_f_string(ast: &Ast, node: NodeId) -> bool {
    let mut current = node;
    let mut count = 0;
    while let Some(parent) = ast.parent(current) {
        if matches!(ast.kind(parent), NodeKind::Expr(Expr::JoinedStr { .. }))
            && ast.field(parent) != Some(Field::FormatSpec)
        {
            count += 1;
        }
        current = parent;
    }
    count > 1
}
