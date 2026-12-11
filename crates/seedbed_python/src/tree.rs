use alloc::vec::Vec;

use crate::text::TextRange;

#[derive(Clone, Copy)]
pub struct NodeId(pub u32);

#[derive(Clone, Copy)]
pub enum ExprContext {
    Load,
    Store,
}

#[derive(Clone, Copy)]
pub enum Operator {
    Add,
    Sub,
    Mult,
    MatMult,
    Div,
    Mod,
    Pow,
    LShift,
    RShift,
    BitOr,
    BitXor,
    BitAnd,
    FloorDiv,
}

#[derive(Clone, Copy)]
pub enum UnaryOperator {
    Invert,
    Not,
    UAdd,
    USub,
}

#[derive(Clone, Copy)]
pub enum BoolOperator {
    And,
    Or,
}

#[derive(Clone, Copy)]
pub enum CmpOperator {
    Eq,
    NotEq,
    Lt,
    LtE,
    Gt,
    GtE,
    Is,
    IsNot,
    In,
    NotIn,
}

#[derive(Clone, Copy)]
pub enum Constant {
    True,
    False,
    None,
    Ellipsis,
    Number,
}

pub enum NodeKind {
    Module {
        body: Vec<NodeId>,
    },
    Expr {
        value: NodeId,
    },
    Pass,
    Raise {
        exc: Option<NodeId>,
        cause: Option<NodeId>,
    },
    BoolOp {
        op: BoolOperator,
        values: Vec<NodeId>,
    },
    NamedExpr {
        target: NodeId,
        value: NodeId,
    },
    BinOp {
        left: NodeId,
        op: Operator,
        right: NodeId,
    },
    UnaryOp {
        op: UnaryOperator,
        operand: NodeId,
    },
    IfExp {
        test: NodeId,
        body: NodeId,
        orelse: NodeId,
    },
    Await {
        value: NodeId,
    },
    Compare {
        left: NodeId,
        ops: Vec<CmpOperator>,
        comparators: Vec<NodeId>,
    },
    Call {
        func: NodeId,
        args: Vec<NodeId>,
        keywords: Vec<NodeId>,
    },
    Constant {
        value: Constant,
    },
    Attribute {
        value: NodeId,
        attr: TextRange,
        ctx: ExprContext,
    },
    Subscript {
        value: NodeId,
        slice: NodeId,
        ctx: ExprContext,
    },
    Starred {
        value: NodeId,
        ctx: ExprContext,
    },
    Name {
        ctx: ExprContext,
    },
    Tuple {
        elts: Vec<NodeId>,
        ctx: ExprContext,
    },
}

pub struct Node {
    pub kind: NodeKind,
    pub range: TextRange,
}

pub struct Tree {
    pub nodes: Vec<Node>,
    pub root: NodeId,
}
