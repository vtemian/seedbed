use std::cmp::Ordering;

use seedbed_project::PythonVersion;
use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, Integer, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::constant_values;
use crate::ruff::seen_name;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const OUTDATED_VERSION_BLOCK: Rule = Rule {
    name: "outdated-version-block",
    summary: "a version check that the minimum Python version decides",
    advice: "remove the outdated branch",
    origin: Origin::Ruff("UP036"),
    exempt_roles: &[],
    check: Check::File(check),
};

enum Verdict {
    Outdated(NodeId),
    Invalid(NodeId),
    Kept,
    Stop,
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let Some(target) = file.config.target else {
        return;
    };
    if !file.ast.source().contains("version_info") {
        return;
    }
    for statement in file.ast.of_kind(NodeType::If) {
        if is_elif(file.ast, statement) {
            continue;
        }
        check_chain(file, target, statement, found);
    }
}

fn check_chain(
    file: &FileContext<'_>,
    target: PythonVersion,
    statement: NodeId,
    found: &mut Diagnostics,
) {
    let mut next = Some(statement);
    while let Some(branch) = next {
        let NodeKind::Stmt(Stmt::If { test, orelse, .. }) = file.ast.kind(branch) else {
            return;
        };
        match judge(file, target, *test) {
            Verdict::Outdated(node) => {
                let message = "version block is outdated for the minimum Python version";
                found.push(file, node, message.to_owned());
            }
            Verdict::Invalid(node) => {
                found.push(file, node, "version specifier is invalid".to_owned());
            }
            Verdict::Kept => {}
            Verdict::Stop => return,
        }
        next = match file.ast.list(*orelse) {
            [only] if is_elif(file.ast, *only) => Some(*only),
            _ => None,
        };
    }
}

fn is_elif(ast: &Ast, statement: NodeId) -> bool {
    ast.text(ast.range(statement)).starts_with("elif")
}

fn judge(file: &FileContext<'_>, target: PythonVersion, test: NodeId) -> Verdict {
    let ast = file.ast;
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = ast.kind(test)
    else {
        return Verdict::Kept;
    };
    let ([op], [comparison]) = (ast.operators(*ops), ast.list(*comparators)) else {
        return Verdict::Kept;
    };
    if !is_version(file, *left) {
        return Verdict::Kept;
    }
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(*comparison) {
        return judge_tuple(ast, target, *op, (test, *comparison), ast.list(*elts));
    }
    match constant_values::integer(ast, *comparison) {
        Some(value) => judge_major(&value, *op, (test, *comparison)),
        None => Verdict::Kept,
    }
}

fn is_version(file: &FileContext<'_>, node: NodeId) -> bool {
    let sliced = if let NodeKind::Expr(Expr::Subscript { value, .. }) = file.ast.kind(node) {
        *value
    } else {
        node
    };
    let names = |node: NodeId, path: &str| {
        matches!(
            file.ast.kind(node),
            NodeKind::Expr(Expr::Name { .. } | Expr::Attribute { .. })
        ) && seen_name::qualified_name(file, Place::file(node)).is_some_and(|name| name.is(path))
    };
    names(sliced, "sys.version_info") || names(node, "sys.version_info.major")
}

fn judge_major(value: &Integer, op: CmpOperator, (test, comparison): (NodeId, NodeId)) -> Verdict {
    let Some(value) = value.small().and_then(|value| u8::try_from(value).ok()) else {
        return Verdict::Invalid(comparison);
    };
    let is_ordered = matches!(
        op,
        CmpOperator::Eq
            | CmpOperator::NotEq
            | CmpOperator::Lt
            | CmpOperator::LtE
            | CmpOperator::Gt
            | CmpOperator::GtE
    );
    if matches!(value, 2 | 3) && is_ordered {
        Verdict::Outdated(test)
    } else {
        Verdict::Stop
    }
}

fn judge_tuple(
    ast: &Ast,
    target: PythonVersion,
    op: CmpOperator,
    (test, comparison): (NodeId, NodeId),
    elements: &[NodeId],
) -> Verdict {
    let or_equal = match op {
        CmpOperator::Lt | CmpOperator::GtE => false,
        CmpOperator::LtE | CmpOperator::Gt => true,
        CmpOperator::Eq
        | CmpOperator::NotEq
        | CmpOperator::Is
        | CmpOperator::IsNot
        | CmpOperator::In
        | CmpOperator::NotIn => return Verdict::Kept,
    };
    let version: Option<Vec<Integer>> = elements
        .iter()
        .map(|element| constant_values::integer(ast, *element))
        .collect();
    let Some(version) = version else {
        return Verdict::Stop;
    };
    match is_always_older(&version, target, or_equal) {
        Some(true) => Verdict::Outdated(test),
        Some(false) => Verdict::Kept,
        None => Verdict::Invalid(comparison),
    }
}

fn is_always_older(version: &[Integer], target: PythonVersion, or_equal: bool) -> Option<bool> {
    let part = |value: &Integer| value.small().and_then(|value| u8::try_from(value).ok());
    let mut parts = version.iter();
    let Some(major) = parts.next() else {
        return Some(false);
    };
    match u32::from(part(major)?).cmp(&target.major) {
        Ordering::Less => return Some(true),
        Ordering::Greater => return Some(false),
        Ordering::Equal => {}
    }
    let Some(minor) = parts.next() else {
        return Some(true);
    };
    let minor = u32::from(part(minor)?);
    let micro = match parts.next() {
        Some(micro) => Some(part(micro)?),
        None => None,
    };
    Some(if or_equal {
        minor < target.minor
    } else if let Some(micro) = micro {
        minor < target.minor || (minor == target.minor && micro == 0)
    } else {
        minor <= target.minor
    })
}
