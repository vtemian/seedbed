use std::collections::BTreeSet;

use seedbed_python::{Expr, NodeId, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::constant_values;
use crate::ruff::percent_format::{self, Error, Summary};
use crate::ruff::python_type::{self, PythonType, Resolved};
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const PERCENT_FORMAT_INVALID_FORMAT: Rule = Rule {
    name: "percent-format-invalid-format",
    summary: "a % format string that cannot be parsed",
    advice: "fix the conversion specifiers",
    origin: Origin::Ruff("F501"),
    exempt_roles: &[],
    check: Check::File(invalid_format),
};

pub(super) const PERCENT_FORMAT_EXPECTED_MAPPING: Rule = Rule {
    name: "percent-format-expected-mapping",
    summary: "named % placeholders given a sequence",
    advice: "pass a dict",
    origin: Origin::Ruff("F502"),
    exempt_roles: &[],
    check: Check::File(expected_mapping),
};

pub(super) const PERCENT_FORMAT_EXPECTED_SEQUENCE: Rule = Rule {
    name: "percent-format-expected-sequence",
    summary: "positional % placeholders given a mapping",
    advice: "pass a tuple",
    origin: Origin::Ruff("F503"),
    exempt_roles: &[],
    check: Check::File(expected_sequence),
};

pub(super) const PERCENT_FORMAT_EXTRA_NAMED_ARGUMENTS: Rule = Rule {
    name: "percent-format-extra-named-arguments",
    summary: "a mapping key that no % placeholder uses",
    advice: "remove the unused keys",
    origin: Origin::Ruff("F504"),
    exempt_roles: &[],
    check: Check::File(extra_named_arguments),
};

pub(super) const PERCENT_FORMAT_MISSING_ARGUMENT: Rule = Rule {
    name: "percent-format-missing-argument",
    summary: "a % placeholder that no mapping key fills",
    advice: "add the missing keys",
    origin: Origin::Ruff("F505"),
    exempt_roles: &[],
    check: Check::File(missing_argument),
};

pub(super) const PERCENT_FORMAT_MIXED_POSITIONAL_AND_NAMED: Rule = Rule {
    name: "percent-format-mixed-positional-and-named",
    summary: "a % format string mixing positional and named placeholders",
    advice: "use one kind of placeholder",
    origin: Origin::Ruff("F506"),
    exempt_roles: &[],
    check: Check::File(mixed_positional_and_named),
};

pub(super) const PERCENT_FORMAT_POSITIONAL_COUNT_MISMATCH: Rule = Rule {
    name: "percent-format-positional-count-mismatch",
    summary: "a wrong number of % substitutions",
    advice: "match the arguments to the placeholders",
    origin: Origin::Ruff("F507"),
    exempt_roles: &[],
    check: Check::File(positional_count_mismatch),
};

pub(super) const PERCENT_FORMAT_STAR_REQUIRES_SEQUENCE: Rule = Rule {
    name: "percent-format-star-requires-sequence",
    summary: "a * width or precision given a mapping",
    advice: "pass a tuple",
    origin: Origin::Ruff("F508"),
    exempt_roles: &[],
    check: Check::File(star_requires_sequence),
};

pub(super) const PERCENT_FORMAT_UNSUPPORTED_FORMAT_CHARACTER: Rule = Rule {
    name: "percent-format-unsupported-format-character",
    summary: "an unsupported % format character",
    advice: "use a supported conversion",
    origin: Origin::Ruff("F509"),
    exempt_roles: &[],
    check: Check::File(unsupported_format_character),
};

type Read<'text> = Result<Summary<'text>, Error>;

type Judge = fn(&Ast, NodeId, &Read<'_>) -> Option<String>;

fn invalid_format(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_invalid_format);
}

fn expected_mapping(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_expected_mapping);
}

fn expected_sequence(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_expected_sequence);
}

fn extra_named_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_extra_named_arguments);
}

fn missing_argument(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_missing_argument);
}

fn mixed_positional_and_named(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_mixed_positional_and_named);
}

fn positional_count_mismatch(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_positional_count_mismatch);
}

fn star_requires_sequence(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_star_requires_sequence);
}

fn unsupported_format_character(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_unsupported_format_character);
}

fn report(file: &FileContext<'_>, found: &mut Diagnostics, judge: Judge) {
    for site in sites::of_kind(file, NodeType::BinOp) {
        if let Some(message) = judged(site, judge) {
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn judged(site: Site<'_>, judge: Judge) -> Option<String> {
    let NodeKind::Expr(Expr::BinOp {
        left,
        op: Operator::Mod,
        right,
    }) = site.ast.kind(site.node)
    else {
        return None;
    };
    let text = constant_values::text(site.ast, *left)?;
    judge(site.ast, *right, &percent_format::summary(&text))
}

fn judge_invalid_format(_ast: &Ast, _right: NodeId, read: &Read<'_>) -> Option<String> {
    let problem = match read.as_ref().err()? {
        Error::UnmatchedKeyParentheses => "incomplete format key",
        Error::Incomplete => "incomplete format",
        Error::TooBig => "width or precision too big",
        Error::UnsupportedCharacter(_) => return None,
    };
    Some(format!("% format string is invalid: {problem}"))
}

fn judge_unsupported_format_character(
    _ast: &Ast,
    _right: NodeId,
    read: &Read<'_>,
) -> Option<String> {
    let Err(Error::UnsupportedCharacter(character)) = read else {
        return None;
    };
    Some(format!(
        "% format string has unsupported format character {character}"
    ))
}

fn judge_expected_mapping(ast: &Ast, right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    let is_sequence = matches!(
        ast.kind(right),
        NodeKind::Expr(
            Expr::List { .. }
                | Expr::Tuple { .. }
                | Expr::Set { .. }
                | Expr::ListComp { .. }
                | Expr::SetComp { .. }
                | Expr::GeneratorExp { .. }
        )
    );
    (!summary.keys.is_empty() && is_sequence)
        .then(|| "% format string expected a mapping but got a sequence".to_owned())
}

fn judge_expected_sequence(ast: &Ast, right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    (summary.positional > 1 && is_mapping(ast, right))
        .then(|| "% format string expected a sequence but got a mapping".to_owned())
}

fn judge_star_requires_sequence(ast: &Ast, right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    (summary.starred && is_mapping(ast, right))
        .then(|| "% format string * specifier requires a sequence".to_owned())
}

fn is_mapping(ast: &Ast, node: NodeId) -> bool {
    matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::Dict { .. } | Expr::DictComp { .. })
    )
}

fn judge_mixed_positional_and_named(_ast: &Ast, _right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    (summary.positional > 0 && !summary.keys.is_empty())
        .then(|| "% format string mixes positional and named placeholders".to_owned())
}

fn keys_of(ast: &Ast, node: NodeId) -> Option<Vec<NodeId>> {
    let NodeKind::Expr(Expr::Dict { keys, .. }) = ast.kind(node) else {
        return None;
    };
    ast.optional_list(*keys).iter().copied().collect()
}

fn judge_extra_named_arguments(ast: &Ast, right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read
        .as_ref()
        .ok()
        .filter(|summary| summary.positional == 0)?;
    let keys = keys_of(ast, right)?;
    let extra: Vec<_> = keys
        .iter()
        .filter_map(|key| constant_values::text(ast, *key))
        .filter(|key| !summary.keys.contains(key.as_ref()))
        .collect();
    (!extra.is_empty()).then(|| {
        let names = extra.join(", ");
        format!("% format string has unused named arguments: {names}")
    })
}

fn judge_missing_argument(ast: &Ast, right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read
        .as_ref()
        .ok()
        .filter(|summary| summary.positional == 0)?;
    let keys = keys_of(ast, right)?;
    let given: Option<BTreeSet<_>> = keys
        .iter()
        .map(|key| constant_values::text(ast, *key))
        .collect();
    let given = given?;
    let missing: Vec<_> = summary
        .keys
        .iter()
        .copied()
        .filter(|key| !given.contains(*key))
        .collect();
    (!missing.is_empty()).then(|| {
        let names = missing.join(", ");
        format!("% format string is missing arguments for: {names}")
    })
}

fn judge_positional_count_mismatch(ast: &Ast, right: NodeId, read: &Read<'_>) -> Option<String> {
    let summary = read
        .as_ref()
        .ok()
        .filter(|summary| summary.keys.is_empty())?;
    let wanted = summary.positional;
    let given = given(ast, right, wanted)?;
    (given != wanted)
        .then(|| format!("% format string has {wanted} placeholders but {given} substitutions"))
}

fn given(ast: &Ast, right: NodeId, wanted: usize) -> Option<usize> {
    if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(right) {
        let elements = ast.list(*elts);
        let is_unpacked = elements
            .iter()
            .any(|element| matches!(ast.kind(*element), NodeKind::Expr(Expr::Starred { .. })));
        return (!is_unpacked).then_some(elements.len());
    }
    match python_type::of(ast, right) {
        Resolved::Atom(PythonType::Tuple) => None,
        Resolved::Atom(_) => Some(1),
        Resolved::Union | Resolved::Unknown | Resolved::TypeError => (wanted == 0).then_some(1),
    }
}
