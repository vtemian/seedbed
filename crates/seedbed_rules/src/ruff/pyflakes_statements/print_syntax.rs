use seedbed_python::{Expr, NodeKind, Operator};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::{BindingKind, Place, QuotedId, Target};

use crate::diagnostic::Diagnostics;
use crate::ruff::binding_facts;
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
        if !is_builtin_print(file, tree, place) {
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

fn is_builtin_print(file: &FileContext<'_>, tree: &Ast, place: Place) -> bool {
    if matches!(
        tree.kind(place.node),
        NodeKind::Expr(Expr::Attribute { .. })
    ) {
        return is_named_print(file, place);
    }
    let NodeKind::Expr(Expr::Name { id, .. }) = tree.kind(place.node) else {
        return false;
    };
    let Some(reference) = file.semantic.reference_at(place) else {
        return false;
    };
    match binding_facts::linear(file).target(reference) {
        Target::Builtin | Target::Starred => tree.identifier(*id) == "print",
        Target::Binding(binding) => {
            matches!(file.semantic.binding(binding).kind, BindingKind::Import(_))
                && is_named_print(file, place)
        }
        Target::Implicit | Target::Undefined => false,
    }
}

fn is_named_print(file: &FileContext<'_>, place: Place) -> bool {
    file.semantic
        .qualified_names(file.ast, place)
        .last()
        .is_some_and(|name| name.is("builtins.print"))
}
