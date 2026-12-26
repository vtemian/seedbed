use seedbed_python::{NodeId, NodeKind, TextRange, TokenKind};

use crate::diagnostic::Diagnostics;
use crate::ruff::annotations_and_messages::signatures;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const ARGS_TYPE: Rule = Rule {
    name: "missing-type-args",
    summary: "*args without an annotation",
    advice: "annotate the parameter",
    origin: Origin::Ruff("ANN002"),
    exempt_roles: &[],
    check: Check::File(check_args),
};

pub(super) const ARGUMENT_TYPE: Rule = Rule {
    name: "missing-type-function-argument",
    summary: "a parameter without an annotation",
    advice: "annotate the parameter",
    origin: Origin::Ruff("ANN001"),
    exempt_roles: &[],
    check: Check::File(check_argument),
};

pub(super) const KWARGS_TYPE: Rule = Rule {
    name: "missing-type-kwargs",
    summary: "**kwargs without an annotation",
    advice: "annotate the parameter",
    origin: Origin::Ruff("ANN003"),
    exempt_roles: &[],
    check: Check::File(check_kwargs),
};

fn check_argument(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !signatures::has_bare_parameter(file) {
        return;
    }
    for signature in signatures::checked(file) {
        for parameter in signature.named_parameters(file) {
            report(
                file,
                parameter,
                ("", file.ast.range(parameter).start),
                found,
            );
        }
    }
}

fn check_args(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !signatures::has_bare_parameter(file) {
        return;
    }
    for signature in signatures::checked(file) {
        if let Some(parameter) = signature.arguments.vararg {
            report(file, parameter, ("*", star_start(file, parameter)), found);
        }
    }
}

fn check_kwargs(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !signatures::has_bare_parameter(file) {
        return;
    }
    for signature in signatures::checked(file) {
        if let Some(parameter) = signature.arguments.kwarg {
            report(file, parameter, ("**", star_start(file, parameter)), found);
        }
    }
}

fn star_start(file: &FileContext<'_>, parameter: NodeId) -> usize {
    let range = file.ast.range(parameter);
    let tokens = file.ast.tokens();
    let before = tokens.partition_point(|token| token.range.start < range.start);
    let mut star = tokens.get(..before).unwrap_or_default().iter().rev();
    star.find(|token| matches!(token.kind, TokenKind::Star | TokenKind::DoubleStar))
        .map_or(range.start, |token| token.range.start)
}

fn report(
    file: &FileContext<'_>,
    parameter: NodeId,
    (marker, from): (&str, usize),
    found: &mut Diagnostics,
) {
    let NodeKind::Arg(arg) = file.ast.kind(parameter) else {
        return;
    };
    if arg.annotation.is_none() {
        let name = &*file.ast.identifier(arg.arg);
        let message = format!("{marker}{name} has no type annotation");
        let end = file.ast.range(parameter).end;
        found.push_range(&file.place, TextRange { start: from, end }, message);
    }
}
