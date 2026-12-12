use alloc::vec::Vec;

use crate::error::ParseError;
use crate::text::TextRange;

#[derive(Clone, Copy)]
pub struct NodeId(pub u32);

#[derive(Clone, Copy)]
pub struct NodeList {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy)]
pub struct IdentifierList {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy)]
pub struct OptionalNodeList {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy)]
pub struct CmpOperatorList {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy)]
pub enum LiteralKind {
    Int,
    Float,
    Complex,
    Str,
    Bytes,
    True,
    False,
    None,
    Ellipsis,
}

#[derive(Clone, Copy)]
pub struct Literal {
    pub range: TextRange,
    pub kind: LiteralKind,
}

#[derive(Clone, Copy)]
pub enum ExprContext {
    Load,
    Store,
    Del,
}

#[derive(Clone, Copy)]
pub enum BoolOperator {
    And,
    Or,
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

pub enum Mod {
    Module {
        body: NodeList,
        type_ignores: NodeList,
    },
    Interactive {
        body: NodeList,
    },
    Expression {
        body: NodeId,
    },
    FunctionType {
        argtypes: NodeList,
        returns: NodeId,
    },
}

pub enum Stmt {
    FunctionDef {
        name: TextRange,
        args: NodeId,
        body: NodeList,
        decorator_list: NodeList,
        returns: Option<NodeId>,
        type_comment: Option<Literal>,
        type_params: NodeList,
    },
    AsyncFunctionDef {
        name: TextRange,
        args: NodeId,
        body: NodeList,
        decorator_list: NodeList,
        returns: Option<NodeId>,
        type_comment: Option<Literal>,
        type_params: NodeList,
    },
    ClassDef {
        name: TextRange,
        bases: NodeList,
        keywords: NodeList,
        body: NodeList,
        decorator_list: NodeList,
        type_params: NodeList,
    },
    Return {
        value: Option<NodeId>,
    },
    Delete {
        targets: NodeList,
    },
    Assign {
        targets: NodeList,
        value: NodeId,
        type_comment: Option<Literal>,
    },
    TypeAlias {
        name: NodeId,
        type_params: NodeList,
        value: NodeId,
    },
    AugAssign {
        target: NodeId,
        op: Operator,
        value: NodeId,
    },
    AnnAssign {
        target: NodeId,
        annotation: NodeId,
        value: Option<NodeId>,
        simple: u32,
    },
    For {
        target: NodeId,
        iter: NodeId,
        body: NodeList,
        orelse: NodeList,
        type_comment: Option<Literal>,
    },
    AsyncFor {
        target: NodeId,
        iter: NodeId,
        body: NodeList,
        orelse: NodeList,
        type_comment: Option<Literal>,
    },
    While {
        test: NodeId,
        body: NodeList,
        orelse: NodeList,
    },
    If {
        test: NodeId,
        body: NodeList,
        orelse: NodeList,
    },
    With {
        items: NodeList,
        body: NodeList,
        type_comment: Option<Literal>,
    },
    AsyncWith {
        items: NodeList,
        body: NodeList,
        type_comment: Option<Literal>,
    },
    Match {
        subject: NodeId,
        cases: NodeList,
    },
    Raise {
        exc: Option<NodeId>,
        cause: Option<NodeId>,
    },
    Try {
        body: NodeList,
        handlers: NodeList,
        orelse: NodeList,
        finalbody: NodeList,
    },
    TryStar {
        body: NodeList,
        handlers: NodeList,
        orelse: NodeList,
        finalbody: NodeList,
    },
    Assert {
        test: NodeId,
        msg: Option<NodeId>,
    },
    Import {
        names: NodeList,
    },
    ImportFrom {
        module: Option<TextRange>,
        names: NodeList,
        level: Option<u32>,
    },
    Global {
        names: IdentifierList,
    },
    Nonlocal {
        names: IdentifierList,
    },
    Expr {
        value: NodeId,
    },
    Pass,
    Break,
    Continue,
}

pub enum Expr {
    BoolOp {
        op: BoolOperator,
        values: NodeList,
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
    Lambda {
        args: NodeId,
        body: NodeId,
    },
    IfExp {
        test: NodeId,
        body: NodeId,
        orelse: NodeId,
    },
    Dict {
        keys: OptionalNodeList,
        values: NodeList,
    },
    Set {
        elts: NodeList,
    },
    ListComp {
        elt: NodeId,
        generators: NodeList,
    },
    SetComp {
        elt: NodeId,
        generators: NodeList,
    },
    DictComp {
        key: NodeId,
        value: NodeId,
        generators: NodeList,
    },
    GeneratorExp {
        elt: NodeId,
        generators: NodeList,
    },
    Await {
        value: NodeId,
    },
    Yield {
        value: Option<NodeId>,
    },
    YieldFrom {
        value: NodeId,
    },
    Compare {
        left: NodeId,
        ops: CmpOperatorList,
        comparators: NodeList,
    },
    Call {
        func: NodeId,
        args: NodeList,
        keywords: NodeList,
    },
    FormattedValue {
        value: NodeId,
        conversion: u32,
        format_spec: Option<NodeId>,
    },
    Interpolation {
        value: NodeId,
        str: Literal,
        conversion: u32,
        format_spec: Option<NodeId>,
    },
    JoinedStr {
        values: NodeList,
    },
    TemplateStr {
        values: NodeList,
    },
    Constant {
        value: Literal,
        kind: Option<Literal>,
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
        id: TextRange,
        ctx: ExprContext,
    },
    List {
        elts: NodeList,
        ctx: ExprContext,
    },
    Tuple {
        elts: NodeList,
        ctx: ExprContext,
    },
    Slice {
        lower: Option<NodeId>,
        upper: Option<NodeId>,
        step: Option<NodeId>,
    },
}

pub struct Comprehension {
    pub target: NodeId,
    pub iter: NodeId,
    pub ifs: NodeList,
    pub is_async: u32,
}

pub enum ExceptHandler {
    ExceptHandler {
        type_: Option<NodeId>,
        name: Option<TextRange>,
        body: NodeList,
    },
}

pub struct Arguments {
    pub posonlyargs: NodeList,
    pub args: NodeList,
    pub vararg: Option<NodeId>,
    pub kwonlyargs: NodeList,
    pub kw_defaults: OptionalNodeList,
    pub kwarg: Option<NodeId>,
    pub defaults: NodeList,
}

pub struct Arg {
    pub arg: TextRange,
    pub annotation: Option<NodeId>,
    pub type_comment: Option<Literal>,
}

pub struct Keyword {
    pub arg: Option<TextRange>,
    pub value: NodeId,
}

pub struct Alias {
    pub name: TextRange,
    pub asname: Option<TextRange>,
}

pub struct WithItem {
    pub context_expr: NodeId,
    pub optional_vars: Option<NodeId>,
}

pub struct MatchCase {
    pub pattern: NodeId,
    pub guard: Option<NodeId>,
    pub body: NodeList,
}

pub enum Pattern {
    MatchValue {
        value: NodeId,
    },
    MatchSingleton {
        value: Literal,
    },
    MatchSequence {
        patterns: NodeList,
    },
    MatchMapping {
        keys: NodeList,
        patterns: NodeList,
        rest: Option<TextRange>,
    },
    MatchClass {
        cls: NodeId,
        patterns: NodeList,
        kwd_attrs: IdentifierList,
        kwd_patterns: NodeList,
    },
    MatchStar {
        name: Option<TextRange>,
    },
    MatchAs {
        pattern: Option<NodeId>,
        name: Option<TextRange>,
    },
    MatchOr {
        patterns: NodeList,
    },
}

pub enum TypeIgnore {
    TypeIgnore { lineno: u32, tag: Literal },
}

pub enum TypeParam {
    TypeVar {
        name: TextRange,
        bound: Option<NodeId>,
        default_value: Option<NodeId>,
    },
    ParamSpec {
        name: TextRange,
        default_value: Option<NodeId>,
    },
    TypeVarTuple {
        name: TextRange,
        default_value: Option<NodeId>,
    },
}

pub enum NodeKind {
    Mod(Mod),
    Stmt(Stmt),
    Expr(Expr),
    Comprehension(Comprehension),
    ExceptHandler(ExceptHandler),
    Arguments(Arguments),
    Arg(Arg),
    Keyword(Keyword),
    Alias(Alias),
    WithItem(WithItem),
    MatchCase(MatchCase),
    Pattern(Pattern),
    TypeIgnore(TypeIgnore),
    TypeParam(TypeParam),
}

impl NodeKind {
    #[must_use]
    pub fn has_position(&self) -> bool {
        match self {
            NodeKind::Mod(_) => false,
            NodeKind::Stmt(_) => true,
            NodeKind::Expr(_) => true,
            NodeKind::Comprehension(_) => false,
            NodeKind::ExceptHandler(_) => true,
            NodeKind::Arguments(_) => false,
            NodeKind::Arg(_) => true,
            NodeKind::Keyword(_) => true,
            NodeKind::Alias(_) => true,
            NodeKind::WithItem(_) => false,
            NodeKind::MatchCase(_) => false,
            NodeKind::Pattern(_) => true,
            NodeKind::TypeIgnore(_) => false,
            NodeKind::TypeParam(_) => true,
        }
    }
}

pub struct Node {
    pub kind: NodeKind,
    pub range: TextRange,
}

pub struct Tree {
    pub nodes: Vec<Node>,
    pub lists: Vec<NodeId>,
    pub identifiers: Vec<TextRange>,
    pub optional_lists: Vec<Option<NodeId>>,
    pub cmp_operators: Vec<CmpOperator>,
    pub root: NodeId,
}

impl Tree {
    pub fn push(&mut self, node: Node) -> Result<NodeId, ParseError> {
        let Ok(index) = u32::try_from(self.nodes.len()) else {
            return Err(ParseError::TooLarge);
        };
        self.nodes.push(node);
        Ok(NodeId(index))
    }

    pub fn push_list(&mut self, items: &[NodeId]) -> Result<NodeList, ParseError> {
        let Ok(start) = u32::try_from(self.lists.len()) else {
            return Err(ParseError::TooLarge);
        };
        let mut index = 0;
        while index < items.len() {
            let Ok(_) = u32::try_from(self.lists.len()) else {
                return Err(ParseError::TooLarge);
            };
            self.lists.push(items[index]);
            index += 1;
        }
        let Ok(end) = u32::try_from(self.lists.len()) else {
            return Err(ParseError::TooLarge);
        };
        Ok(NodeList {
            start,
            len: end - start,
        })
    }

    pub fn push_identifiers(&mut self, items: &[TextRange]) -> Result<IdentifierList, ParseError> {
        let Ok(start) = u32::try_from(self.identifiers.len()) else {
            return Err(ParseError::TooLarge);
        };
        let mut index = 0;
        while index < items.len() {
            let Ok(_) = u32::try_from(self.identifiers.len()) else {
                return Err(ParseError::TooLarge);
            };
            self.identifiers.push(items[index]);
            index += 1;
        }
        let Ok(end) = u32::try_from(self.identifiers.len()) else {
            return Err(ParseError::TooLarge);
        };
        Ok(IdentifierList {
            start,
            len: end - start,
        })
    }

    pub fn push_optional_list(
        &mut self,
        items: &[Option<NodeId>],
    ) -> Result<OptionalNodeList, ParseError> {
        let Ok(start) = u32::try_from(self.optional_lists.len()) else {
            return Err(ParseError::TooLarge);
        };
        let mut index = 0;
        while index < items.len() {
            let Ok(_) = u32::try_from(self.optional_lists.len()) else {
                return Err(ParseError::TooLarge);
            };
            self.optional_lists.push(items[index]);
            index += 1;
        }
        let Ok(end) = u32::try_from(self.optional_lists.len()) else {
            return Err(ParseError::TooLarge);
        };
        Ok(OptionalNodeList {
            start,
            len: end - start,
        })
    }

    pub fn push_cmp_operators(
        &mut self,
        items: &[CmpOperator],
    ) -> Result<CmpOperatorList, ParseError> {
        let Ok(start) = u32::try_from(self.cmp_operators.len()) else {
            return Err(ParseError::TooLarge);
        };
        let mut index = 0;
        while index < items.len() {
            let Ok(_) = u32::try_from(self.cmp_operators.len()) else {
                return Err(ParseError::TooLarge);
            };
            self.cmp_operators.push(items[index]);
            index += 1;
        }
        let Ok(end) = u32::try_from(self.cmp_operators.len()) else {
            return Err(ParseError::TooLarge);
        };
        Ok(CmpOperatorList {
            start,
            len: end - start,
        })
    }
}
