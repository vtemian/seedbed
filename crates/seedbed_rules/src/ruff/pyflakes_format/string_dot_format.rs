use std::collections::BTreeSet;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::brace_format::{self, Error, Summary};
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::constant_values;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const STRING_DOT_FORMAT_EXTRA_NAMED_ARGUMENTS: Rule = Rule {
    name: "string-dot-format-extra-named-arguments",
    summary: "a keyword argument that no .format placeholder uses",
    advice: "remove the unused arguments",
    origin: Origin::Ruff("F522"),
    exempt_roles: &[],
    check: Check::File(extra_named_arguments),
};

pub(super) const STRING_DOT_FORMAT_EXTRA_POSITIONAL_ARGUMENTS: Rule = Rule {
    name: "string-dot-format-extra-positional-arguments",
    summary: "a positional argument that no .format placeholder uses",
    advice: "remove the unused arguments",
    origin: Origin::Ruff("F523"),
    exempt_roles: &[],
    check: Check::File(extra_positional_arguments),
};

pub(super) const STRING_DOT_FORMAT_INVALID_FORMAT: Rule = Rule {
    name: "string-dot-format-invalid-format",
    summary: "a .format string that cannot be parsed",
    advice: "fix the braces",
    origin: Origin::Ruff("F521"),
    exempt_roles: &[],
    check: Check::File(invalid_format),
};

pub(super) const STRING_DOT_FORMAT_MISSING_ARGUMENTS: Rule = Rule {
    name: "string-dot-format-missing-arguments",
    summary: "a .format placeholder that no argument fills",
    advice: "add the missing arguments",
    origin: Origin::Ruff("F524"),
    exempt_roles: &[],
    check: Check::File(missing_arguments),
};

pub(super) const STRING_DOT_FORMAT_MIXING_AUTOMATIC: Rule = Rule {
    name: "string-dot-format-mixing-automatic",
    summary: "a .format string mixing automatic and manual numbering",
    advice: "number all fields or none",
    origin: Origin::Ruff("F525"),
    exempt_roles: &[],
    check: Check::File(mixing_automatic),
};

type Read<'text> = Result<Summary<'text>, Error>;

type Judge = fn(&Ast, Call<'_>, &Read<'_>) -> Option<String>;

fn extra_named_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_extra_named_arguments);
}

fn extra_positional_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_extra_positional_arguments);
}

fn invalid_format(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_invalid_format);
}

fn missing_arguments(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_missing_arguments);
}

fn mixing_automatic(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, judge_mixing_automatic);
}

fn report(file: &FileContext<'_>, found: &mut Diagnostics, judge: Judge) {
    for site in sites::of_kind(file, NodeType::Call) {
        if let Some(message) = judged(site, judge) {
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn judged(site: Site<'_>, judge: Judge) -> Option<String> {
    let call = call_arguments::call(site.ast, site.node)?;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return None;
    };
    if site.ast.identifier(*attr) != "format" {
        return None;
    }
    let text = constant_values::text(site.ast, *value)?;
    judge(site.ast, call, &brace_format::summary(&text))
}

fn judge_invalid_format(_ast: &Ast, _call: Call<'_>, read: &Read<'_>) -> Option<String> {
    let problem = read.as_ref().err()?.message();
    Some(format!(
        ".format call has an invalid format string: {problem}"
    ))
}

fn is_starred(ast: &Ast, node: NodeId) -> bool {
    matches!(ast.kind(node), NodeKind::Expr(Expr::Starred { .. }))
}

struct Named<'ast> {
    names: Vec<std::borrow::Cow<'ast, str>>,
    unpacked: bool,
}

fn named<'ast>(ast: &'ast Ast, call: Call<'_>) -> Named<'ast> {
    let mut named = Named {
        names: Vec::new(),
        unpacked: false,
    };
    for keyword in call.keywords {
        match call_arguments::keyword_parts(ast, *keyword) {
            Some((Some(name), _)) => named.names.push(ast.identifier(name)),
            Some((None, _)) | None => named.unpacked = true,
        }
    }
    named
}

fn judge_extra_named_arguments(ast: &Ast, call: Call<'_>, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    let given = named(ast, call);
    if given.unpacked {
        return None;
    }
    let used: BTreeSet<_> = summary.keywords.iter().copied().collect();
    let extra: Vec<_> = given
        .names
        .into_iter()
        .filter(|name| !used.contains(name.as_ref()))
        .collect();
    (!extra.is_empty()).then(|| {
        let names = extra.join(", ");
        format!(".format call has unused named arguments: {names}")
    })
}

fn judge_extra_positional_arguments(ast: &Ast, call: Call<'_>, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    let used: BTreeSet<_> = summary.indices.iter().copied().collect();
    let extra: Vec<_> = call
        .args
        .iter()
        .enumerate()
        .filter(|(at, argument)| {
            !(is_starred(ast, **argument) || *at < summary.automatic || used.contains(at))
        })
        .map(|(at, _)| at.to_string())
        .collect();
    (!extra.is_empty()).then(|| {
        let positions = extra.join(", ");
        format!(".format call has unused arguments at positions: {positions}")
    })
}

fn judge_missing_arguments(ast: &Ast, call: Call<'_>, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    let given = named(ast, call);
    if given.unpacked || call.args.iter().any(|argument| is_starred(ast, *argument)) {
        return None;
    }
    let names: BTreeSet<&str> = given.names.iter().map(AsRef::as_ref).collect();
    let count = call.args.len();
    let missing: Vec<String> = (count..summary.automatic)
        .chain(summary.indices.iter().copied().filter(|at| *at >= count))
        .map(|at| at.to_string())
        .chain(
            summary
                .keywords
                .iter()
                .filter(|keyword| !names.contains(*keyword))
                .map(|keyword| (*keyword).to_owned()),
        )
        .collect();
    (!missing.is_empty()).then(|| {
        let names = missing.join(", ");
        format!(".format call is missing arguments for: {names}")
    })
}

fn judge_mixing_automatic(_ast: &Ast, _call: Call<'_>, read: &Read<'_>) -> Option<String> {
    let summary = read.as_ref().ok()?;
    (summary.automatic > 0 && !summary.indices.is_empty())
        .then(|| ".format string mixes automatic and manual numbering".to_owned())
}
