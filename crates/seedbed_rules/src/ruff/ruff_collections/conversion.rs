use seedbed_python::{Expr, NodeId, NodeKind, TokenKind};
use seedbed_python_ast::{Field, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::star_builtins;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const EXPLICIT_F_STRING_TYPE_CONVERSION: Rule = Rule {
    name: "explicit-f-string-type-conversion",
    summary: "str(), repr() or ascii() in an f-string field",
    advice: "use a conversion flag",
    origin: Origin::Ruff("RUF010"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::JoinedStr) {
        check_string(file, site, found);
    }
}

fn check_string(file: &FileContext<'_>, site: Site<'_>, found: &mut Diagnostics) {
    let ast = site.ast;
    let NodeKind::Expr(Expr::JoinedStr { values }) = ast.kind(site.node) else {
        return;
    };
    if ast.field(site.node) == Some(Field::FormatSpec) {
        return;
    }
    let mut stopped_at = None;
    for node in ast.list(*values) {
        if stopped_at.is_some_and(|end| !is_past_a_part(site, end, ast.range(*node).start)) {
            continue;
        }
        stopped_at = None;
        match verdict(file, site, *node) {
            Verdict::Skipped => {}
            Verdict::Stops => stopped_at = Some(ast.range(*node).end),
            Verdict::Reported(value) => {
                let message = "use a conversion flag instead of a call".to_owned();
                found.push_range(&file.place, site.range(value), message);
            }
        }
    }
}

fn is_past_a_part(site: Site<'_>, from: usize, to: usize) -> bool {
    let tokens = site.ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < from);
    let mut nested = 0_usize;
    for token in tokens
        .iter()
        .skip(first)
        .take_while(|token| token.range.start < to)
    {
        if token.kind == TokenKind::FstringStart {
            nested += 1;
        } else if token.kind == TokenKind::FstringEnd {
            let Some(outer) = nested.checked_sub(1) else {
                return true;
            };
            nested = outer;
        }
    }
    false
}

enum Verdict {
    Skipped,
    Stops,
    Reported(NodeId),
}

fn verdict(file: &FileContext<'_>, site: Site<'_>, field: NodeId) -> Verdict {
    let ast = site.ast;
    let NodeKind::Expr(Expr::FormattedValue {
        value, conversion, ..
    }) = ast.kind(field)
    else {
        return Verdict::Skipped;
    };
    let mut after = tokens_after(site, *value);
    let is_debug = after.next() == Some(TokenKind::Equal);
    let is_converted = if is_debug {
        after.next() == Some(TokenKind::Exclamation)
    } else {
        *conversion != u32::MAX
    };
    if is_converted {
        return Verdict::Skipped;
    }
    let Some(argument) =
        call_arguments::call(ast, *value).and_then(|call| converted(file, site, call))
    else {
        return Verdict::Skipped;
    };
    let is_starred = matches!(ast.kind(argument), NodeKind::Expr(Expr::Starred { .. }));
    if is_starred || is_debug {
        return Verdict::Stops;
    }
    Verdict::Reported(*value)
}

fn tokens_after(site: Site<'_>, value: NodeId) -> impl Iterator<Item = TokenKind> {
    let tokens = site.ast.tokens();
    let end = site.ast.range(value).end;
    let after = tokens.partition_point(|token| token.range.start < end);
    tokens
        .iter()
        .skip(after)
        .map(|token| token.kind)
        .filter(|kind| {
            !matches!(
                kind,
                TokenKind::Rpar | TokenKind::Comment | TokenKind::NonLogicalNewline
            )
        })
}

fn converted(file: &FileContext<'_>, site: Site<'_>, call: Call<'_>) -> Option<NodeId> {
    let name = star_builtins::name_at(file, site, call.func)?;
    if name.is("builtins.str") {
        let is_single = call.args.len() + call.keywords.len() == 1;
        return call.argument("object", 0).filter(|_| is_single);
    }
    if name.is("builtins.repr") || name.is("builtins.ascii") {
        let is_single = call.args.len() == 1 && call.keywords.is_empty();
        return call.args.first().copied().filter(|_| is_single);
    }
    None
}
