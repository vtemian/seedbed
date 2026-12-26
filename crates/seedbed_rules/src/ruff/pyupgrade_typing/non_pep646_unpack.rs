use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Field, NodeType};
use seedbed_python_semantic::Place;

use crate::diagnostic::Diagnostics;
use crate::ruff::{target_version, typing_places};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const NON_PEP646_UNPACK: Rule = Rule {
    name: "non-pep646-unpack",
    summary: "Unpack where a star would do",
    advice: "write *X",
    origin: Origin::Ruff("UP044"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    if !target_version::targets(file, 11) {
        return;
    }
    for place in typing_places::places(file, &[NodeType::Subscript]) {
        let ast = typing_places::tree(file, place);
        let NodeKind::Expr(Expr::Subscript { value, slice, .. }) = ast.kind(place.node) else {
            continue;
        };
        let simple = matches!(
            ast.kind(*slice),
            NodeKind::Expr(Expr::Name { .. } | Expr::Subscript { .. } | Expr::Attribute { .. })
        );
        let value = Place {
            node: *value,
            ..place
        };
        if simple
            && typing_places::is_typing(file, value, "Unpack")
            && (is_in_subscript_index(ast, place.node) || is_vararg(file, place))
        {
            let message = "use `*` for unpacking".to_owned();
            found.push_range(&file.place, typing_places::range(file, place), message);
        }
    }
}

fn is_in_subscript_index(ast: &Ast, node: NodeId) -> bool {
    let mut current = node;
    while let Some(parent) = ast.parent(current) {
        if let NodeKind::Expr(Expr::Subscript { slice, .. }) = ast.kind(parent) {
            return is_index(ast, *slice, node);
        }
        if matches!(ast.kind(parent), NodeKind::Stmt(_)) {
            return false;
        }
        current = parent;
    }
    false
}

fn is_index(ast: &Ast, slice: NodeId, node: NodeId) -> bool {
    if slice.0 == node.0 {
        return true;
    }
    matches!(
        ast.kind(slice),
        NodeKind::Expr(Expr::Tuple { elts, .. })
            if ast.list(*elts).iter().any(|element| element.0 == node.0)
    )
}

fn is_vararg(file: &FileContext<'_>, place: Place) -> bool {
    place.quoted.is_none()
        && file.ast.field(place.node) == Some(Field::Annotation)
        && file
            .ast
            .parent(place.node)
            .is_some_and(|parameter| file.ast.field(parameter) == Some(Field::Vararg))
}
