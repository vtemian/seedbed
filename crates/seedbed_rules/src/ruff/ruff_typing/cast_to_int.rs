use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Operator, UnaryOperator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::typed_bindings::{self, Wanted};
use crate::ruff::{resolved_names, seen_name};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const CAST_TO_INT: Rule = Rule {
    name: "unnecessary-cast-to-int",
    summary: "int() of a value that is already an int",
    advice: "drop the int call",
    origin: Origin::Ruff("RUF046"),
    exempt_roles: &[],
    check: Check::File(check),
};

const INTEGERS: &[&str] = &[
    ".len",
    "builtins.len",
    ".id",
    "builtins.id",
    ".hash",
    "builtins.hash",
    ".ord",
    "builtins.ord",
    ".int",
    "builtins.int",
    "math.comb",
    "math.factorial",
    "math.gcd",
    "math.lcm",
    "math.isqrt",
    "math.perm",
    "math.ceil",
    "math.floor",
    "math.trunc",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Number {
    Bool,
    Int,
    Float,
    Complex,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let ([argument], []) = (call.args, call.keywords) else {
            continue;
        };
        if resolved_names::is_builtin_named(file, site.place(call.func), "int")
            && is_already_int(file, site, *argument)
        {
            found.push_range(
                &file.place,
                site.range(site.node),
                "value being cast to `int` is already an integer".to_owned(),
            );
        }
    }
}

fn is_already_int(file: &FileContext<'_>, site: Site<'_>, argument: NodeId) -> bool {
    if number_of(site.ast, argument) == Some(Number::Int) {
        return true;
    }
    let Some(inner) = call_arguments::call(site.ast, argument) else {
        return false;
    };
    let Some(name) = seen_name::qualified_name(file, site.place(inner.func)) else {
        return false;
    };
    if resolved_names::builtin_member(&name) == Some("round") {
        return rounds_to_int(file, site, inner);
    }
    INTEGERS.iter().any(|path| name.is(path))
}

fn rounds_to_int(file: &FileContext<'_>, site: Site<'_>, call: Call<'_>) -> bool {
    let ast = site.ast;
    let is_starred =
        |node: &NodeId| matches!(ast.kind(*node), NodeKind::Expr(Expr::Starred { .. }));
    let has_spread = call.keywords.iter().any(|keyword| {
        call_arguments::keyword_parts(ast, *keyword).is_some_and(|(arg, _)| arg.is_none())
    });
    if call.args.len() + call.keywords.len() > 2 || call.args.iter().any(is_starred) || has_spread {
        return false;
    }
    let Some(number) = call.argument("number", 0) else {
        return false;
    };
    let digits = call.argument("ndigits", 1).filter(|digits| {
        !matches!(
            ast.kind(*digits),
            NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::None)
        )
    });
    let Some(digits) = digits else {
        return true;
    };
    if number_of(ast, digits) != Some(Number::Int) {
        return false;
    }
    if matches!(ast.kind(number), NodeKind::Expr(Expr::Name { .. })) {
        return typed_bindings::only_names(file, site.place(number), Wanted::Int);
    }
    number_of(ast, number) == Some(Number::Int)
}

fn number_of(ast: &Ast, node: NodeId) -> Option<Number> {
    let mut waiting = vec![(node, false)];
    let mut values: Vec<Option<Number>> = Vec::new();
    while let Some((node, are_ready)) = waiting.pop() {
        let parts = parts(ast, node);
        if parts.is_empty() {
            values.push(literal_number(ast, node));
        } else if are_ready {
            let start = values.len().saturating_sub(parts.len());
            let taken = values.split_off(start);
            values.push(combined(ast, node, &taken));
        } else {
            waiting.push((node, true));
            waiting.extend(parts.into_iter().rev().map(|part| (part, false)));
        }
    }
    values.pop().flatten()
}

fn parts(ast: &Ast, node: NodeId) -> Vec<NodeId> {
    let NodeKind::Expr(expression) = ast.kind(node) else {
        return Vec::new();
    };
    if let Expr::NamedExpr { value, .. } = expression {
        return vec![*value];
    }
    if let Expr::IfExp { body, orelse, .. } = expression {
        return vec![*body, *orelse];
    }
    if let Expr::BoolOp { values, .. } = expression {
        return ast.list(*values).to_vec();
    }
    if let Expr::UnaryOp {
        op: UnaryOperator::Invert | UnaryOperator::UAdd | UnaryOperator::USub,
        operand,
    } = expression
    {
        return vec![*operand];
    }
    if let Expr::BinOp { left, right, .. } = expression {
        return vec![*left, *right];
    }
    Vec::new()
}

fn literal_number(ast: &Ast, node: NodeId) -> Option<Number> {
    if let NodeKind::Expr(Expr::UnaryOp {
        op: UnaryOperator::Not,
        ..
    }) = ast.kind(node)
    {
        return Some(Number::Bool);
    }
    let NodeKind::Expr(Expr::Constant { value, .. }) = ast.kind(node) else {
        return None;
    };
    match value.kind {
        LiteralKind::Int => Some(Number::Int),
        LiteralKind::Float => Some(Number::Float),
        LiteralKind::Complex => Some(Number::Complex),
        LiteralKind::True | LiteralKind::False => Some(Number::Bool),
        LiteralKind::Str | LiteralKind::Bytes | LiteralKind::None | LiteralKind::Ellipsis => None,
    }
}

fn combined(ast: &Ast, node: NodeId, values: &[Option<Number>]) -> Option<Number> {
    let numbers = values.iter().copied().collect::<Option<Vec<_>>>()?;
    let kind = ast.kind(node);
    if let NodeKind::Expr(Expr::UnaryOp { op, .. }) = kind {
        let number = *numbers.first()?;
        return match (op, number) {
            (UnaryOperator::Invert, Number::Bool | Number::Int) => Some(Number::Int),
            (UnaryOperator::Invert | UnaryOperator::Not, _) => None,
            (UnaryOperator::UAdd | UnaryOperator::USub, Number::Bool) => Some(Number::Int),
            (UnaryOperator::UAdd | UnaryOperator::USub, number) => Some(number),
        };
    }
    if let NodeKind::Expr(Expr::BinOp { op, .. }) = kind {
        let [left, right] = numbers.as_slice() else {
            return None;
        };
        return binary(*op, (*left, *right));
    }
    numbers.into_iter().reduce(wider)
}

fn wider(left: Number, right: Number) -> Number {
    match (left, right) {
        (Number::Complex, _) | (_, Number::Complex) => Number::Complex,
        (Number::Float, _) | (_, Number::Float) => Number::Float,
        (Number::Int, _) | (_, Number::Int) => Number::Int,
        (Number::Bool, Number::Bool) => Number::Bool,
    }
}

fn binary(operator: Operator, (left, right): (Number, Number)) -> Option<Number> {
    let coerced = wider(wider(left, right), Number::Int);
    match operator {
        Operator::Add
        | Operator::Sub
        | Operator::Mult
        | Operator::Mod
        | Operator::FloorDiv
        | Operator::Pow => Some(coerced),
        Operator::Div => Some(if coerced == Number::Int {
            Number::Float
        } else {
            coerced
        }),
        Operator::BitAnd
        | Operator::BitOr
        | Operator::BitXor
        | Operator::LShift
        | Operator::RShift => (coerced == Number::Int).then_some(Number::Int),
        Operator::MatMult => None,
    }
}
