use std::collections::HashMap;
use std::num::FpCategory;

use seedbed_python::{Expr, NodeId, NodeKind, NodeList, OptionalNodeList};
use seedbed_python_ast::{Ast, Constant};
use seedbed_python_semantic::Place;

use crate::ruff::star_builtins;
use crate::run::FileContext;

const NO_CONVERSION: u32 = u32::MAX;

#[derive(Clone, Copy, Default)]
struct Text {
    is_empty: bool,
    is_filled: bool,
}

pub(super) fn of(file: &FileContext<'_>, place: Place) -> Option<bool> {
    let ast = file.semantic.tree(file.ast, place);
    let mut node = place.node;
    loop {
        let NodeKind::Expr(expression) = ast.kind(node) else {
            return None;
        };
        match expression {
            Expr::Lambda { .. } | Expr::GeneratorExp { .. } | Expr::TemplateStr { .. } => {
                return Some(true);
            }
            Expr::Constant { .. } => return Some(of_constant(&ast.constant(node)?)),
            Expr::JoinedStr { .. } => return of_joined(ast, node),
            Expr::List { elts, .. } | Expr::Set { elts } | Expr::Tuple { elts, .. } => {
                return of_elements(ast, *elts);
            }
            Expr::Dict { keys, .. } => return of_keys(ast, *keys),
            Expr::Call {
                func,
                args,
                keywords,
            } => {
                if !is_initializer(
                    file,
                    ast,
                    Place {
                        node: *func,
                        ..place
                    },
                ) || keywords.len != 0
                {
                    return None;
                }
                match ast.list(*args) {
                    [] => return Some(false),
                    [only] if !is_never_iterated(ast, *only) => node = *only,
                    _ => return None,
                }
            }
            Expr::BoolOp { .. }
            | Expr::NamedExpr { .. }
            | Expr::BinOp { .. }
            | Expr::UnaryOp { .. }
            | Expr::IfExp { .. }
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::DictComp { .. }
            | Expr::Await { .. }
            | Expr::Yield { .. }
            | Expr::YieldFrom { .. }
            | Expr::Compare { .. }
            | Expr::FormattedValue { .. }
            | Expr::Interpolation { .. }
            | Expr::Attribute { .. }
            | Expr::Subscript { .. }
            | Expr::Starred { .. }
            | Expr::Name { .. }
            | Expr::Slice { .. } => return None,
        }
    }
}

fn of_constant(constant: &Constant<'_>) -> bool {
    match constant {
        Constant::Text(value) => !value.is_empty(),
        Constant::Bytes(value) => !value.is_empty(),
        Constant::Integer(value) => value.small() != Some(0),
        Constant::Float(value) | Constant::Imaginary(value) => value.classify() != FpCategory::Zero,
        Constant::Bool(value) => *value,
        Constant::None => false,
        Constant::Ellipsis => true,
    }
}

fn of_elements(ast: &Ast, elts: NodeList) -> Option<bool> {
    let elements = ast.list(elts);
    if elements.is_empty() {
        return Some(false);
    }
    let is_spread =
        |element: &NodeId| matches!(ast.kind(*element), NodeKind::Expr(Expr::Starred { .. }));
    (!elements.iter().all(is_spread)).then_some(true)
}

fn of_keys(ast: &Ast, keys: OptionalNodeList) -> Option<bool> {
    let keys = ast.optional_list(keys);
    if keys.is_empty() {
        return Some(false);
    }
    keys.iter().any(Option::is_some).then_some(true)
}

fn is_initializer(file: &FileContext<'_>, ast: &Ast, func: Place) -> bool {
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(func.node) else {
        return false;
    };
    matches!(
        &*ast.identifier(*id),
        "list" | "tuple" | "set" | "dict" | "frozenset"
    ) && star_builtins::is_unbound(file, func)
}

fn is_never_iterated(ast: &Ast, node: NodeId) -> bool {
    let is_lazy = matches!(
        ast.kind(node),
        NodeKind::Expr(Expr::TemplateStr { .. } | Expr::Lambda { .. } | Expr::GeneratorExp { .. })
    );
    is_lazy
        || matches!(
            ast.constant(node),
            Some(
                Constant::Integer(_)
                    | Constant::Float(_)
                    | Constant::Imaginary(_)
                    | Constant::Bool(_)
                    | Constant::None
                    | Constant::Ellipsis
            )
        )
}

fn of_joined(ast: &Ast, joined: NodeId) -> Option<bool> {
    let mut nodes = vec![joined];
    let mut at = 0;
    while let Some(node) = nodes.get(at).copied() {
        at += 1;
        match ast.kind(node) {
            NodeKind::Expr(Expr::JoinedStr { values }) => {
                nodes.extend_from_slice(ast.list(*values));
            }
            NodeKind::Expr(Expr::FormattedValue { value, .. } | Expr::NamedExpr { value, .. }) => {
                nodes.push(*value);
            }
            NodeKind::Expr(Expr::IfExp { body, orelse, .. }) => nodes.extend([*body, *orelse]),
            NodeKind::Mod(_)
            | NodeKind::Stmt(_)
            | NodeKind::Expr(_)
            | NodeKind::Comprehension(_)
            | NodeKind::ExceptHandler(_)
            | NodeKind::Arguments(_)
            | NodeKind::Arg(_)
            | NodeKind::Keyword(_)
            | NodeKind::Alias(_)
            | NodeKind::WithItem(_)
            | NodeKind::MatchCase(_)
            | NodeKind::Pattern(_)
            | NodeKind::TypeIgnore(_)
            | NodeKind::TypeParam(_) => {}
        }
    }
    let mut texts = HashMap::new();
    for node in nodes.into_iter().rev() {
        let text = text_of(ast, node, &texts);
        texts.insert(node.0, text);
    }
    let text = texts.get(&joined.0).copied().unwrap_or_default();
    if text.is_empty {
        return Some(false);
    }
    text.is_filled.then_some(true)
}

fn text_of(ast: &Ast, node: NodeId, texts: &HashMap<u32, Text>) -> Text {
    let known = |node: &NodeId| texts.get(&node.0).copied().unwrap_or_default();
    let NodeKind::Expr(expression) = ast.kind(node) else {
        return Text::default();
    };
    match expression {
        Expr::JoinedStr { values } => {
            let parts = ast.list(*values);
            Text {
                is_empty: parts.iter().all(|part| known(part).is_empty),
                is_filled: parts.iter().any(|part| known(part).is_filled),
            }
        }
        Expr::FormattedValue {
            value,
            conversion,
            format_spec,
        } => Text {
            is_empty: *conversion == NO_CONVERSION
                && format_spec.is_none()
                && known(value).is_empty,
            is_filled: format_spec.is_none() && known(value).is_filled,
        },
        Expr::NamedExpr { value, .. } => Text {
            is_empty: false,
            is_filled: known(value).is_filled,
        },
        Expr::IfExp { body, orelse, .. } => Text {
            is_empty: false,
            is_filled: known(body).is_filled && known(orelse).is_filled,
        },
        Expr::Constant { .. } => match ast.constant(node) {
            Some(Constant::Text(value)) => Text {
                is_empty: value.is_empty(),
                is_filled: !value.is_empty(),
            },
            _ => Text {
                is_empty: false,
                is_filled: true,
            },
        },
        Expr::Lambda { .. }
        | Expr::Dict { .. }
        | Expr::Set { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::DictComp { .. }
        | Expr::List { .. }
        | Expr::Tuple { .. }
        | Expr::TemplateStr { .. } => Text {
            is_empty: false,
            is_filled: true,
        },
        Expr::BoolOp { .. }
        | Expr::BinOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::GeneratorExp { .. }
        | Expr::Await { .. }
        | Expr::Yield { .. }
        | Expr::YieldFrom { .. }
        | Expr::Compare { .. }
        | Expr::Interpolation { .. }
        | Expr::Call { .. }
        | Expr::Attribute { .. }
        | Expr::Subscript { .. }
        | Expr::Starred { .. }
        | Expr::Name { .. }
        | Expr::Slice { .. } => Text::default(),
    }
}
