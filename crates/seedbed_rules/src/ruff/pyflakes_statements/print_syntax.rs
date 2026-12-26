use seedbed_python::{Expr, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{Place, QuotedId};

use crate::diagnostic::Diagnostics;
use crate::ruff::resolved_names;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const INVALID_PRINT_SYNTAX: Rule = Rule {
    name: "invalid-print-syntax",
    summary: "a Python 2 print redirection",
    advice: "pass the stream as print(..., file=stream)",
    origin: Origin::Ruff("F633"),
    exempt_roles: &[],
    check: Check::File(check_invalid_print_syntax),
};

fn check_invalid_print_syntax(file: &FileContext<'_>, found: &mut Diagnostics) {
    check_tree(file, (file.ast, None), found);
    for (id, quoted) in file.semantic.quoted() {
        check_tree(file, (quoted.annotation.ast(), Some(id)), found);
    }
}

fn check_tree(
    file: &FileContext<'_>,
    (tree, quoted): (&Ast, Option<QuotedId>),
    found: &mut Diagnostics,
) {
    for node in tree.of_kind(NodeType::BinOp) {
        let NodeKind::Expr(Expr::BinOp {
            left,
            op: Operator::RShift,
            ..
        }) = tree.kind(node)
        else {
            continue;
        };
        let place = Place {
            quoted,
            node: *left,
        };
        if !resolved_names::is_builtin_named(file, place, "print") {
            continue;
        }
        let range = match quoted {
            Some(quoted) => file.semantic.reported_range(quoted, *left),
            None => tree.range(*left),
        };
        let message = "`>>` does not redirect the print function";
        found.push_range(&file.place, range, message.to_owned());
    }
}
