use crate::tree::{Arena, Items, NodeId, NodeKind};

#[derive(Clone, Copy)]
pub struct Children {
    pub(super) parent: NodeId,
    field: u8,
    index: usize,
}

#[derive(Clone, Copy)]
pub enum WalkError {
    InvalidNode,
    InvalidChild,
}

enum Slot {
    Child(NodeId),
    Skip,
    End,
}

fn one(id: NodeId, index: usize) -> Slot {
    if index == 0 {
        Slot::Child(id)
    } else {
        Slot::Skip
    }
}

fn optional(id: Option<NodeId>, index: usize) -> Slot {
    match id {
        Some(id) => one(id, index),
        None => Slot::Skip,
    }
}

fn many(items: &Items, index: usize) -> Slot {
    if index < items.values.len() {
        Slot::Child(items.values[index])
    } else {
        Slot::Skip
    }
}

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
fn arguments(items: &Option<Items>, index: usize) -> Slot {
    match items {
        Some(items) => many(items, index),
        None => Slot::Skip,
    }
}

fn single(value: NodeId, field: u8, i: usize) -> Slot {
    match field {
        0 => one(value, i),
        _ => Slot::End,
    }
}

fn pair(first: NodeId, second: NodeId, field: u8, i: usize) -> Slot {
    match field {
        0 => one(first, i),
        1 => one(second, i),
        _ => Slot::End,
    }
}

fn triple(first: NodeId, second: NodeId, third: NodeId, field: u8, i: usize) -> Slot {
    match field {
        0 => one(first, i),
        1 => one(second, i),
        2 => one(third, i),
        _ => Slot::End,
    }
}

fn slot(kind: &NodeKind, field: u8, i: usize) -> Slot {
    match kind {
        NodeKind::Identifier
        | NodeKind::NumberKeyword
        | NodeKind::ThisKeyword
        | NodeKind::NumericLiteral
        | NodeKind::BigIntLiteral
        | NodeKind::StringLiteral
        | NodeKind::RegularExpressionLiteral
        | NodeKind::SlashToken
        | NodeKind::GreaterThanGreaterThanToken
        | NodeKind::EqualsGreaterThanToken
        | NodeKind::EndOfFileToken => Slot::End,
        NodeKind::TypeParameter { name: value }
        | NodeKind::ParenthesizedExpression { value }
        | NodeKind::JsxExpression { value }
        | NodeKind::VariableStatement {
            declaration_list: value,
        }
        | NodeKind::ExpressionStatement { value } => single(*value, field, i),
        NodeKind::TypeReference {
            name,
            arguments: args,
        } => match field {
            0 => one(*name, i),
            1 => arguments(args, i),
            _ => Slot::End,
        },
        NodeKind::Parameter { name, annotation } => match field {
            0 => one(*name, i),
            1 => optional(*annotation, i),
            _ => Slot::End,
        },
        NodeKind::BinaryExpression { lhs, op, rhs } => triple(*lhs, *op, *rhs, field, i),
        NodeKind::PropertyAccessExpression { base, name } => pair(*base, *name, field, i),
        NodeKind::JsxAttribute { name, value } => pair(*name, *value, field, i),
        NodeKind::CallExpression { base, types, args } => match field {
            0 => one(*base, i),
            1 => arguments(types, i),
            2 => many(args, i),
            _ => Slot::End,
        },
        NodeKind::ArrowFunction {
            types,
            params,
            arrow,
            body,
        } => match field {
            0 => many(types, i),
            1 => many(params, i),
            2 => one(*arrow, i),
            3 => one(*body, i),
            _ => Slot::End,
        },
        NodeKind::JsxSelfClosingElement {
            tag_name,
            types,
            attrs,
        } => match field {
            0 => one(*tag_name, i),
            1 => arguments(types, i),
            2 => one(*attrs, i),
            _ => Slot::End,
        },
        NodeKind::JsxAttributes { properties }
        | NodeKind::VariableDeclarationList {
            declarations: properties,
            ..
        } => match field {
            0 => many(properties, i),
            _ => Slot::End,
        },
        NodeKind::SourceFile {
            statements,
            end_of_file,
        } => match field {
            0 => many(statements, i),
            1 => one(*end_of_file, i),
            _ => Slot::End,
        },
        NodeKind::VariableDeclaration {
            name,
            annotation,
            initializer,
        } => match field {
            0 => one(*name, i),
            1 => optional(*annotation, i),
            2 => one(*initializer, i),
            _ => Slot::End,
        },
        NodeKind::IfStatement {
            condition,
            yes,
            otherwise,
        } => match field {
            0 => one(*condition, i),
            1 => one(*yes, i),
            2 => optional(*otherwise, i),
            _ => Slot::End,
        },
    }
}

impl Children {
    #[must_use]
    pub fn of(parent: NodeId) -> Self {
        Self {
            parent,
            field: 0,
            index: 0,
        }
    }

    pub fn next(&mut self, arena: &Arena) -> Result<Option<NodeId>, WalkError> {
        let Some(node) = arena.node(self.parent) else {
            return Err(WalkError::InvalidNode);
        };
        let id = loop {
            match slot(&node.kind, self.field, self.index) {
                Slot::Child(id) => break id,
                Slot::Skip => {
                    self.field += 1;
                    self.index = 0;
                }
                Slot::End => return Ok(None),
            }
        };
        if id.0 >= self.parent.0 {
            return Err(WalkError::InvalidChild);
        }
        self.index += 1;
        Ok(Some(id))
    }
}
