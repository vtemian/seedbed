use seedbed_python::{CmpOperator, Expr, NodeId, NodeKind, Stmt, TextRange, TokenKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const IN_DICT_KEYS: Rule = Rule {
    name: "in-dict-keys",
    summary: "a membership test or loop over dict.keys()",
    advice: "use the dictionary itself",
    origin: Origin::Ruff("SIM118"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    let kinds = [NodeType::Compare, NodeType::For, NodeType::Comprehension];
    let sites = kinds.map(|kind| sites::of_kind(file, kind));
    for site in sites.into_iter().flatten() {
        let Some((left, right, operator)) = membership(site.ast, site.node) else {
            continue;
        };
        if !is_keys_call(site.ast, right) {
            continue;
        }
        let range = reported(site, left, right);
        let message = format!("use `key {operator} dict` without calling keys");
        found.push_range(&file.place, range, message);
    }
}

fn reported(site: Site<'_>, left: NodeId, right: NodeId) -> TextRange {
    let (first, last) = (site.range(left), site.range(right));
    if first.start == last.start && first.end == last.end {
        return first;
    }
    let written = site.ast.range(left).start;
    let widened = written - grouped_start(site.ast, site.node, left);
    TextRange {
        start: first.start.saturating_sub(widened),
        end: last.end,
    }
}

fn membership(ast: &Ast, node: NodeId) -> Option<(NodeId, NodeId, &'static str)> {
    let kind = ast.kind(node);
    if let NodeKind::Stmt(Stmt::For { target, iter, .. }) = kind {
        return Some((*target, *iter, "in"));
    }
    if let NodeKind::Comprehension(comprehension) = kind {
        return Some((comprehension.target, comprehension.iter, "in"));
    }
    let NodeKind::Expr(Expr::Compare {
        left,
        ops,
        comparators,
    }) = kind
    else {
        return None;
    };
    compared(ast.operators(*ops), ast.list(*comparators))
        .map(|(right, operator)| (*left, right, operator))
}

fn compared(operators: &[CmpOperator], comparators: &[NodeId]) -> Option<(NodeId, &'static str)> {
    let ([operator], [right]) = (operators, comparators) else {
        return None;
    };
    let written = match operator {
        CmpOperator::In => "in",
        CmpOperator::NotIn => "not in",
        CmpOperator::Eq
        | CmpOperator::NotEq
        | CmpOperator::Lt
        | CmpOperator::LtE
        | CmpOperator::Gt
        | CmpOperator::GtE
        | CmpOperator::Is
        | CmpOperator::IsNot => return None,
    };
    Some((*right, written))
}

fn is_keys_call(ast: &Ast, node: NodeId) -> bool {
    let NodeKind::Expr(Expr::Call {
        func,
        args,
        keywords,
    }) = ast.kind(node)
    else {
        return false;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(*func) else {
        return false;
    };
    let is_self = matches!(
        ast.kind(*value),
        NodeKind::Expr(Expr::Name { id, .. }) if ast.identifier(*id) == "self"
    );
    args.len == 0 && keywords.len == 0 && ast.identifier(*attr) == "keys" && !is_self
}

fn grouped_start(ast: &Ast, parent: NodeId, node: NodeId) -> usize {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    let last = tokens.partition_point(|token| token.range.start < range.end);
    let outer = ast.range(parent).start;
    let before = tokens[..first]
        .iter()
        .rev()
        .filter(|token| !is_trivia(token.kind))
        .take_while(|token| token.kind == TokenKind::Lpar && token.range.start >= outer);
    let after = tokens[last..]
        .iter()
        .filter(|token| !is_trivia(token.kind))
        .take_while(|token| token.kind == TokenKind::Rpar);
    before
        .zip(after)
        .last()
        .map_or(range.start, |(open, _)| open.range.start)
}

fn is_trivia(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Comment | TokenKind::NonLogicalNewline)
}
