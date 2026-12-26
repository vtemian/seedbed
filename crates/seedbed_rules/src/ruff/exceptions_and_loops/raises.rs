use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use super::statements::{self, Try};
use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const SPACE_NAMES: &[&str] = &[
    "CHARACTER TABULATION",
    "HORIZONTAL TABULATION",
    "HT",
    "TAB",
    "LINE FEED",
    "NEW LINE",
    "END OF LINE",
    "LF",
    "NL",
    "EOL",
    "LINE TABULATION",
    "VERTICAL TABULATION",
    "VT",
    "FORM FEED",
    "FF",
    "CARRIAGE RETURN",
    "CR",
    "NEXT LINE",
    "NEL",
    "SPACE",
    "SP",
    "NO-BREAK SPACE",
    "NBSP",
    "OGHAM SPACE MARK",
    "EN QUAD",
    "EM QUAD",
    "EN SPACE",
    "EM SPACE",
    "THREE-PER-EM SPACE",
    "FOUR-PER-EM SPACE",
    "SIX-PER-EM SPACE",
    "FIGURE SPACE",
    "PUNCTUATION SPACE",
    "THIN SPACE",
    "HAIR SPACE",
    "LINE SEPARATOR",
    "PARAGRAPH SEPARATOR",
    "NARROW NO-BREAK SPACE",
    "NNBSP",
    "MEDIUM MATHEMATICAL SPACE",
    "MMSP",
    "IDEOGRAPHIC SPACE",
];

pub(super) const RAISE_VANILLA_CLASS: Rule = Rule {
    name: "raise-vanilla-class",
    summary: "Exception or BaseException is raised directly",
    advice: "raise a more specific exception, or define your own",
    origin: Origin::Ruff("TRY002"),
    exempt_roles: &[],
    check: Check::File(check_vanilla_class),
};

pub(super) const RAISE_VANILLA_ARGS: Rule = Rule {
    name: "raise-vanilla-args",
    summary: "a long message is written at the raise instead of in the exception class",
    advice: "build the message in the exception class",
    origin: Origin::Ruff("TRY003"),
    exempt_roles: &[],
    check: Check::File(check_vanilla_args),
};

pub(super) const RAISE_WITHIN_TRY: Rule = Rule {
    name: "raise-within-try",
    summary: "an exception is raised and caught by the same try",
    advice: "move the raise into an inner function",
    origin: Origin::Ruff("TRY301"),
    exempt_roles: &[],
    check: Check::File(check_within_try),
};

fn raised(ast: &Ast, node: NodeId) -> Option<NodeId> {
    if let NodeKind::Stmt(Stmt::Raise { exc: Some(exc), .. }) = ast.kind(node) {
        return Some(*exc);
    }
    None
}

fn check_vanilla_class(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Raise) {
        let Some(exc) = raised(site.ast, site.node) else {
            continue;
        };
        let class = statements::callable(site.ast, exc);
        if statements::is_builtin(file, site, class, &["Exception", "BaseException"]) {
            found.push_range(
                &file.place,
                site.range(exc),
                "create your own exception".to_owned(),
            );
        }
    }
}

fn check_vanilla_args(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Raise) {
        let Some(exc) = raised(site.ast, site.node) else {
            continue;
        };
        let Some(call) = call_arguments::call(site.ast, exc) else {
            continue;
        };
        let Some(first) = call.args.first() else {
            continue;
        };
        if holds_message(site.ast, *first)
            && !statements::is_builtin(file, site, call.func, &["NotImplementedError"])
        {
            let message = "avoid specifying long messages outside the exception class";
            found.push_range(&file.place, site.range(exc), message.to_owned());
        }
    }
}

fn holds_message(ast: &Ast, node: NodeId) -> bool {
    let kind = ast.kind(node);
    let is_text = matches!(kind, NodeKind::Expr(Expr::JoinedStr { .. }))
        || matches!(kind, NodeKind::Expr(Expr::Constant { value, .. })
            if matches!(value.kind, LiteralKind::Str));
    is_text && literal_pieces(ast, ast.range(node)).any(|range| has_space(ast, range))
}

fn literal_pieces(ast: &Ast, range: TextRange) -> impl Iterator<Item = TextRange> + '_ {
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let mut open = 0_usize;
    let mut fields = 0_usize;
    tokens[first..]
        .iter()
        .take_while(move |token| token.range.start < range.end)
        .filter_map(move |token| {
            let kind = token.kind;
            if matches!(kind, TokenKind::FstringStart | TokenKind::TstringStart) {
                open += 1;
            } else if matches!(kind, TokenKind::FstringEnd | TokenKind::TstringEnd) {
                open = open.saturating_sub(1);
            } else if kind == TokenKind::Lbrace {
                fields += 1;
            } else if kind == TokenKind::Rbrace {
                fields = fields.saturating_sub(1);
            }
            let is_outer = (kind == TokenKind::String && open == 0)
                || (kind == TokenKind::FstringMiddle && open == 1 && fields == 0);
            is_outer.then_some(token.range)
        })
}

fn has_space(ast: &Ast, range: TextRange) -> bool {
    let text = ast.literal_text(range);
    let mut rest = &*text;
    while let Some((before, named)) = rest.split_once("\\N{") {
        let (name, after) = named.split_once('}').unwrap_or((named, ""));
        if before.contains(char::is_whitespace) || is_space_name(name) {
            return true;
        }
        rest = after;
    }
    rest.contains(char::is_whitespace)
}

fn is_space_name(name: &str) -> bool {
    SPACE_NAMES
        .iter()
        .any(|space| space.eq_ignore_ascii_case(name))
}

fn check_within_try(file: &FileContext<'_>, found: &mut Diagnostics) {
    for (site, parts) in statements::tries(file) {
        if !parts.handlers.is_empty() {
            check_try(file, (site, parts), found);
        }
    }
}

fn check_try(file: &FileContext<'_>, (site, parts): (Site<'_>, Try<'_>), found: &mut Diagnostics) {
    let ast = site.ast;
    let mut raises = Vec::new();
    statements::walk(ast, parts.body, |node| {
        if raised(ast, node).is_some() {
            raises.push(node);
        }
        !statements::is_try(ast.kind(node))
    });
    if raises.is_empty() {
        return;
    }
    let handled = handled_types(ast, parts.handlers);
    let is_broad = handled
        .iter()
        .any(|caught| statements::is_builtin(file, site, *caught, &["Exception", "BaseException"]));
    for node in raises {
        let Some(exc) = raised(ast, node) else {
            continue;
        };
        let class = statements::callable(ast, exc);
        if is_broad || handled.iter().any(|caught| is_same(ast, *caught, class)) {
            let message = "abstract `raise` to an inner function";
            found.push_range(&file.place, site.range(node), message.to_owned());
        }
    }
}

fn handled_types(ast: &Ast, handlers: &[NodeId]) -> Vec<NodeId> {
    let mut found = Vec::new();
    for handler in handlers {
        let Some(caught) = statements::handler_parts(ast, *handler).and_then(|parts| parts.caught)
        else {
            continue;
        };
        if let NodeKind::Expr(Expr::Tuple { elts, .. }) = ast.kind(caught) {
            found.extend(ast.list(*elts));
        } else {
            found.push(caught);
        }
    }
    found
}

pub(super) fn is_same(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    let mut waiting = vec![(left, right)];
    while let Some((left, right)) = waiting.pop() {
        match (ast.kind(left), ast.kind(right)) {
            (
                NodeKind::Expr(Expr::Name { id: one, .. }),
                NodeKind::Expr(Expr::Name { id: other, .. }),
            ) if ast.identifier(*one) == ast.identifier(*other) => {}
            (
                NodeKind::Expr(Expr::Tuple { elts: one, .. }),
                NodeKind::Expr(Expr::Tuple { elts: other, .. }),
            )
            | (
                NodeKind::Expr(Expr::List { elts: one, .. }),
                NodeKind::Expr(Expr::List { elts: other, .. }),
            ) if one.len == other.len => {
                waiting.extend(
                    ast.list(*one)
                        .iter()
                        .copied()
                        .zip(ast.list(*other).iter().copied()),
                );
            }
            (
                NodeKind::Expr(Expr::Attribute {
                    value: one,
                    attr: first,
                    ..
                }),
                NodeKind::Expr(Expr::Attribute {
                    value: other,
                    attr: second,
                    ..
                }),
            ) if ast.identifier(*first) == ast.identifier(*second) => {
                waiting.push((*one, *other));
            }
            (NodeKind::Expr(Expr::Name { .. } | Expr::Tuple { .. } | Expr::List { .. }), _)
            | (_, NodeKind::Expr(Expr::Name { .. } | Expr::Tuple { .. } | Expr::List { .. })) => {
                return false;
            }
            _ => {
                if !written(ast, ast.range(left)).eq(written(ast, ast.range(right))) {
                    return false;
                }
            }
        }
    }
    true
}

fn written(ast: &Ast, range: TextRange) -> impl Iterator<Item = &str> {
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    tokens[first..]
        .iter()
        .take_while(move |token| token.range.start < range.end)
        .filter(|token| {
            !matches!(
                token.kind,
                TokenKind::Comment | TokenKind::NonLogicalNewline | TokenKind::Newline
            )
        })
        .map(|token| ast.text(token.range))
}
