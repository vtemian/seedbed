pub(crate) mod children;
pub(crate) mod walk;

use alloc::vec::Vec;

use crate::error::ParseError;
use crate::text::Span;
use crate::token::TokenKind;
use crate::trace::Trace;

pub struct Tree {
    pub root: NodeId,
    pub arena: Arena,
    pub log: Trace,
}

#[derive(Clone, Copy)]
pub struct NodeId(usize);

pub struct Items {
    pub span: Span,
    pub values: Vec<NodeId>,
    pub trailing_comma: bool,
}

pub enum NodeKind {
    Identifier,
    NumberKeyword,
    ThisKeyword,
    TypeReference {
        name: NodeId,
        arguments: Option<Items>,
    },
    TypeParameter {
        name: NodeId,
    },
    Parameter {
        name: NodeId,
        annotation: Option<NodeId>,
    },
    NumericLiteral,
    BigIntLiteral,
    StringLiteral,
    RegularExpressionLiteral,
    ParenthesizedExpression {
        value: NodeId,
    },
    SlashToken,
    GreaterThanGreaterThanToken,
    EqualsGreaterThanToken,
    BinaryExpression {
        lhs: NodeId,
        op: NodeId,
        rhs: NodeId,
    },
    PropertyAccessExpression {
        base: NodeId,
        name: NodeId,
    },
    CallExpression {
        base: NodeId,
        types: Option<Items>,
        args: Items,
    },
    ArrowFunction {
        types: Items,
        params: Items,
        arrow: NodeId,
        body: NodeId,
    },
    JsxSelfClosingElement {
        tag_name: NodeId,
        types: Option<Items>,
        attrs: NodeId,
    },
    JsxAttributes {
        properties: Items,
    },
    JsxAttribute {
        name: NodeId,
        value: NodeId,
    },
    JsxExpression {
        value: NodeId,
    },
    SourceFile {
        statements: Items,
        end_of_file: NodeId,
    },
    EndOfFileToken,
    VariableStatement {
        declaration_list: NodeId,
    },
    VariableDeclarationList {
        keyword: TokenKind,
        declarations: Items,
    },
    VariableDeclaration {
        name: NodeId,
        annotation: Option<NodeId>,
        initializer: NodeId,
    },
    ExpressionStatement {
        value: NodeId,
    },
    IfStatement {
        condition: NodeId,
        yes: NodeId,
        otherwise: Option<NodeId>,
    },
}

pub struct Node {
    pub span: Span,
    pub kind: NodeKind,
}

pub struct Arena {
    nodes: Vec<Node>,
}

impl Arena {
    #[must_use]
    pub fn empty() -> Self {
        Self { nodes: Vec::new() }
    }

    pub fn push(&mut self, node: Node) -> Result<NodeId, ParseError> {
        let index = self.nodes.len();
        let Ok(_) = u32::try_from(index) else {
            return Err(ParseError::TooLarge);
        };
        self.nodes.push(node);
        Ok(NodeId(index))
    }

    #[must_use]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        if id.0 < self.nodes.len() {
            Some(&self.nodes[id.0])
        } else {
            None
        }
    }
}
