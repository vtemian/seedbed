use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::error::ParseError;
pub use crate::parser::clause::{parse_export_clause, parse_import_clause, parse_named_bindings};
pub use crate::parser::dispatch::{
    StageError, Value, parse_choice, parse_negative, parse_optional, parse_rule,
};
pub use crate::parser::driver::{probe_incremental, sufficient_depth};
pub use crate::parser::entity::parse_entity_name;
pub use crate::parser::export_namespace::parse_namespace_export_declaration;
pub use crate::parser::jsdoc_path::parse_jsdoc_namepath_type;
pub use crate::parser::jsx_delimiter::{parse_jsx_closing_fragment, parse_jsx_opening_fragment};
pub use crate::parser::jsx_member::{
    parse_jsx_closing_element, parse_jsx_member_name, parse_jsx_tag_name,
};
pub use crate::parser::jsx_word::{parse_jsx_attribute_name, parse_jsx_namespaced_name};
pub use crate::parser::jump::{
    parse_break_statement, parse_continue_statement, parse_debugger_statement,
};
pub use crate::parser::keyword_head::{
    parse_identifier_or_keyword, parse_import_head, parse_meta_property, parse_super_expression,
};
pub use crate::parser::literal_type::parse_literal_type;
pub use crate::parser::modifier::parse_modifier;
pub use crate::parser::modifier_list::parse_modifier_list;
pub use crate::parser::named::{
    parse_module_export_name, parse_namespace_segment, parse_property_access,
    parse_single_parameter,
};
pub use crate::parser::named_list::{parse_named_exports, parse_named_imports};
pub use crate::parser::namespace_word::{parse_namespace_export, parse_namespace_import};
pub use crate::parser::primary::{
    parse_binding_identifier, parse_identifier_reference, parse_label_identifier, parse_literal,
    parse_private_name, parse_property_identifier, parse_super_keyword, parse_this_expression,
};
pub use crate::parser::punctuation::{
    parse_assignment_operator, parse_definite_assignment, parse_empty_statement,
    parse_jsdoc_all_type, parse_rest_binding, parse_rest_parameter, parse_semicolon_element,
};
pub use crate::parser::qualified::parse_qualified_name;
pub use crate::parser::recursive;
pub use crate::parser::signed::{parse_optional_modifier, parse_readonly_modifier};
pub use crate::parser::specifier::{parse_export_specifier, parse_import_specifier};
pub use crate::parser::terminator::{
    Insertion, Terminator, parse_automatic_semicolon, parse_do_while_terminator,
    parse_for_separator, parse_terminator, parse_type_member_terminator,
};
pub use crate::parser::type_word::{parse_async_arrow_head, parse_keyword_type, parse_this_type};
use crate::text::Span;
use crate::token::{Mode, TokenKind};
use crate::trace::Trace;

pub mod check_key_view;
pub mod check_keys;
pub mod check_stack;
pub mod check_view;
pub mod checked;
pub mod file;
mod file_cursor;
pub mod file_hints;
pub mod file_module;
pub mod file_name;
pub mod file_operation;
pub mod file_reparse;
mod file_text;
mod file_trace;
pub mod javascript;
pub(super) mod names;
pub mod pragma;
pub(crate) mod roles;
pub mod source_file;

pub use file::FileKind;
pub use file_operation::Failure as FileError;
pub use source_file::{SourceFile, parse_source_file};

#[derive(Clone, Copy)]
pub struct ClassMemberFlags {
    pub is_async: bool,
    pub declared: bool,
    pub accessor: bool,
}

#[derive(Clone, Copy)]
pub enum JsxEntry {
    Expression,
    Unary,
    Attribute,
    Child,
    Parent(NodeId),
}

#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "Each flag corresponds to a separate property of the Lean grammar context"
)]
pub struct Context {
    pub ambient: bool,
    pub allow_in: bool,
    pub yield_context: bool,
    pub await_context: bool,
    pub parameter_outer_await: bool,
    pub allow_arrow_return: bool,
    pub decorator: bool,
    pub allow_conditional_type: bool,
    pub in_with_statement: bool,
    pub type_probe: bool,
    pub in_jsdoc: bool,
    pub permit_const_modifier: bool,
    pub stop_at_static_block: bool,
    pub jsx_entry: JsxEntry,
    pub declaration_export: Option<bool>,
    pub async_modifier: bool,
    pub class_member: Option<ClassMemberFlags>,
}

impl Context {
    #[must_use]
    pub fn root() -> Self {
        Self {
            ambient: false,
            allow_in: true,
            yield_context: false,
            await_context: false,
            parameter_outer_await: false,
            allow_arrow_return: true,
            decorator: false,
            allow_conditional_type: true,
            in_with_statement: false,
            type_probe: false,
            in_jsdoc: false,
            permit_const_modifier: false,
            stop_at_static_block: false,
            jsx_entry: JsxEntry::Expression,
            declaration_export: None,
            async_modifier: false,
            class_member: None,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Request {
    pub pos: usize,
    pub depth: usize,
    pub context: Context,
}

impl Request {
    #[must_use]
    pub(super) fn fresh_assignment(mut self, pos: usize) -> Self {
        self.pos = pos;
        self.context.allow_arrow_return = true;
        self
    }
}

#[derive(Clone, Copy)]
pub struct NodeId(usize);

impl NodeId {
    pub(super) fn before(self, other: Self) -> bool {
        self.0 < other.0
    }

    pub(super) fn same(self, other: Self) -> bool {
        self.0 == other.0
    }
}

pub struct Items {
    pub span: Span,
    pub values: Vec<NodeId>,
    pub trailing_comma: bool,
}

#[derive(Clone, Copy)]
pub enum ImportPhase {
    Ordinary,
    TypeOnly,
    Deferred,
}

#[derive(Clone, Copy)]
pub enum TypeOperator {
    Keyof,
    Unique,
    Readonly,
}

pub enum Access {
    Call(Option<Items>, Items),
    Tagged(Option<Items>, NodeId),
    Property(NodeId),
    Element(NodeId),
    NonNull,
}

pub struct Suffix {
    pub action: Access,
    pub stop: usize,
}

pub struct Chain {
    pub question: NodeId,
    pub first: Box<Suffix>,
    pub rest: Vec<Suffix>,
    pub stop: usize,
}

#[derive(Clone, Copy)]
pub enum DeclarationKind {
    Var,
    Let,
    Const,
    Using,
    AwaitUsing,
}

pub struct FunctionFields {
    pub star: Option<Span>,
    pub name: Option<NodeId>,
    pub types: Option<Items>,
    pub parameters: Items,
    pub result: Option<NodeId>,
}

pub struct ObjectField {
    pub name: NodeId,
    pub question: Option<Span>,
    pub bang: Option<Span>,
}

pub struct ObjectBody {
    pub types: Option<Items>,
    pub parameters: Items,
    pub result: Option<NodeId>,
    pub body: Option<NodeId>,
}

pub enum Kind {
    Identifier,
    PrivateIdentifier,
    ThisKeyword,
    IntrinsicKeyword,
    ThisType,
    AssertsKeyword,
    ImportAttribute(NodeId, NodeId),
    ImportAttributes(bool, Items, bool),
    ImportType {
        argument: NodeId,
        attributes: Option<NodeId>,
        qualifier: Option<NodeId>,
        arguments: Option<Items>,
    },
    TypeOfImport(NodeId),
    MappedType {
        readonly: Option<NodeId>,
        parameter: NodeId,
        name: Option<NodeId>,
        question: Option<NodeId>,
        ty: Option<NodeId>,
        members: Items,
    },
    TypePredicate {
        modifier: Option<NodeId>,
        subject: NodeId,
        ty: Option<NodeId>,
    },
    MissingTypeReference,
    JsDocFunctionReference,
    JsDocFunctionType(Items, Option<NodeId>),
    JsDocParameter(Option<NodeId>, NodeId),
    JsDocVariadicType(NodeId),
    JsDocOptionalType(NodeId),
    ModuleDeclaration {
        name: NodeId,
        body: Option<NodeId>,
        namespace_keyword: bool,
        nested_namespace: bool,
        global_augmentation: bool,
    },
    ModuleBlock(Items),
    EnumDeclaration(NodeId, Items),
    EnumMember(NodeId, Option<NodeId>),
    TypeReference(NodeId, Option<Items>),
    TypeQuery(NodeId, Option<Items>),
    AsyncKeyword,
    KeywordType(TokenKind),
    TypeOperator(TypeOperator, NodeId),
    Modifier(TokenKind),
    SuperKeyword,
    NullKeyword,
    TrueKeyword,
    FalseKeyword,
    NoSubstitutionTemplateLiteral,
    TemplateHead,
    TemplateMiddle,
    TemplateTail,
    TemplateExpression(NodeId, Items),
    TemplateSpan(NodeId, NodeId),
    TemplateLiteralType(NodeId, Items),
    TemplateLiteralTypeSpan(NodeId, NodeId),
    LiteralType(NodeId),
    ArrayType(NodeId),
    IndexedAccessType(NodeId, NodeId),
    JsDocNullableType(NodeId, bool),
    OptionalType(NodeId),
    RestType(NodeId),
    NamedTupleMember {
        dots: Option<NodeId>,
        name: NodeId,
        question: Option<NodeId>,
        ty: NodeId,
    },
    JsDocNonNullableType(NodeId, bool),
    InferType(NodeId),
    TypeAssertionExpression(NodeId, NodeId),
    PrefixUnaryExpression {
        operator: TokenKind,
        operand: NodeId,
    },
    PostfixUnaryExpression {
        operator: TokenKind,
        operand: NodeId,
    },
    AwaitExpression(NodeId),
    DeleteExpression(NodeId),
    TypeOfExpression(NodeId),
    VoidExpression(NodeId),
    NumericLiteral,
    BigIntLiteral,
    StringLiteral {
        extended_unicode_escape: bool,
    },
    RegularExpressionLiteral,
    EmptyStatement,
    ReturnStatement(Option<NodeId>),
    ThrowStatement(NodeId),
    ExpressionStatement(NodeId),
    IfStatement(NodeId, NodeId, Option<NodeId>),
    WithStatement(NodeId, NodeId),
    LabeledStatement(NodeId, NodeId),
    WhileStatement(NodeId, NodeId),
    DoStatement(NodeId, NodeId),
    ForStatement(Option<NodeId>, Option<NodeId>, Option<NodeId>, NodeId),
    ForInStatement(NodeId, NodeId, NodeId),
    ForOfStatement(Option<Span>, NodeId, NodeId, NodeId),
    SwitchStatement(NodeId, NodeId),
    CaseBlock(Items),
    CaseClause(NodeId, Items),
    DefaultClause(Items),
    TryStatement(NodeId, Option<NodeId>, Option<NodeId>),
    CatchClause(Option<NodeId>, NodeId),
    BreakStatement(Option<NodeId>),
    ContinueStatement(Option<NodeId>),
    DebuggerStatement,
    YieldExpression(Option<NodeId>, Option<NodeId>),
    BinaryExpression(NodeId, NodeId, NodeId),
    AsExpression(NodeId, NodeId),
    SatisfiesExpression(NodeId, NodeId),
    ConditionalExpression(NodeId, NodeId, NodeId, NodeId, NodeId),
    ConditionalType(NodeId, NodeId, NodeId, NodeId),
    SimpleArrow {
        pos: usize,
        modifier: Option<NodeId>,
        parameter_start: usize,
        parameter: NodeId,
        marker: NodeId,
        body: NodeId,
    },
    ParenArrow {
        pos: usize,
        modifier: Option<NodeId>,
        type_parameters: Option<Items>,
        parameters: Items,
        result: Option<NodeId>,
        marker: NodeId,
        body: NodeId,
    },
    EqualsGreaterThanToken,
    IndexSignature(Items, Option<NodeId>),
    CallSignature(Option<Items>, Items, Option<NodeId>),
    ConstructSignature(Option<Items>, Items, Option<NodeId>),
    GetAccessor(NodeId, Option<Items>, Items, Option<NodeId>, Option<NodeId>),
    SetAccessor(NodeId, Option<Items>, Items, Option<NodeId>, Option<NodeId>),
    TypeAliasDeclaration(NodeId, Option<Items>, NodeId),
    FunctionDeclaration(FunctionFields, Option<NodeId>),
    FunctionExpression(usize, Option<Span>, FunctionFields, NodeId),
    FunctionType {
        type_parameters: Option<Items>,
        parameters: Items,
        result: NodeId,
    },
    ConstructorType {
        pos: usize,
        modifier: Option<NodeId>,
        type_parameters: Option<Items>,
        parameters: Items,
        result: NodeId,
    },
    SemicolonClassElement,
    OmittedExpression,
    SpreadElement(NodeId),
    SpreadAssignment(NodeId),
    PropertyAssignment(Option<Items>, ObjectField, NodeId),
    ShorthandPropertyAssignment(Option<Items>, ObjectField, Option<Span>, Option<NodeId>),
    ValueGetter(Option<Items>, NodeId, ObjectBody),
    ValueSetter(Option<Items>, NodeId, ObjectBody),
    MethodDeclaration(Option<Items>, Option<Span>, ObjectField, ObjectBody),
    Block(Items, bool),
    ArrayLiteralExpression(Items, bool),
    ObjectLiteralExpression(Items, bool),
    TupleType(Items),
    IntersectionType(Items),
    UnionType(Items),
    TypeLiteral(Items),
    MethodSignature(NodeId, Option<NodeId>, Option<Items>, Items, Option<NodeId>),
    PropertySignature(NodeId, Option<NodeId>, Option<NodeId>, Option<NodeId>),
    ArrayBindingPattern(Items),
    ObjectBindingPattern(Items),
    ComputedPropertyName(NodeId),
    ParenthesizedExpression(NodeId),
    ParenthesizedType(NodeId),
    VariableStatement(NodeId),
    LoopDeclarations(NodeId),
    VariableDeclarationList(DeclarationKind, Items, bool),
    VariableDeclaration {
        name: NodeId,
        bang: Option<NodeId>,
        ty: Option<NodeId>,
        init: Option<NodeId>,
    },
    BindingElement {
        dot_dot_dot_token: Option<NodeId>,
        property_name: Option<NodeId>,
        name: NodeId,
        initializer: Option<NodeId>,
    },
    DotDotDotToken,
    ExclamationToken,
    QuestionToken,
    ColonToken,
    ReadonlyKeyword,
    PlusToken,
    MinusToken,
    JsDocAllType,
    JsDocUnknownType,
    JsDocNamepathType,
    Operator(TokenKind),
    ImportKeyword,
    MetaProperty {
        keyword: TokenKind,
        name: NodeId,
    },
    QualifiedName {
        left: NodeId,
        right: NodeId,
    },
    JsxOpeningElement(NodeId, Option<Items>, NodeId),
    JsxSelfClosingElement(NodeId, Option<Items>, NodeId),
    JsxElement(NodeId, Items, NodeId),
    JsxFragment(NodeId, Items, NodeId),
    JsxExpression(Option<NodeId>, Option<NodeId>),
    JsxAttributes(Items),
    JsxAttribute(NodeId, Option<NodeId>),
    JsxSpreadAttribute(NodeId),
    JsxText(bool),
    JsxOpeningFragment,
    JsxClosingFragment,
    JsxNamespacedName {
        namespace: NodeId,
        name: NodeId,
    },
    PropertyAccessExpression {
        expression: NodeId,
        name: NodeId,
    },
    ElementAccessExpression(NodeId, NodeId),
    QuestionDotToken,
    Optional(NodeId, Option<NodeId>, Access),
    NonNullExpression(NodeId),
    ClassDeclaration(Option<NodeId>, Option<Items>, Option<Items>, Items),
    ClassExpression(
        Option<Items>,
        Option<NodeId>,
        Option<Items>,
        Option<Items>,
        Items,
    ),
    InterfaceDeclaration(NodeId, Option<Items>, Option<Items>, Items),
    HeritageClause(bool, Items),
    HeritageBase(NodeId),
    ExpressionWithTypeArguments(NodeId, Items),
    CallExpression(NodeId, Items),
    TaggedTemplateExpression(NodeId, NodeId),
    NewExpression(NodeId, Option<Items>),
    JsxClosingElement(NodeId),
    ImportSpecifier {
        is_type_only: bool,
        property_name: Option<NodeId>,
        name: NodeId,
    },
    ExportSpecifier {
        is_type_only: bool,
        property_name: Option<NodeId>,
        name: NodeId,
    },
    NamedImports(Items),
    NamedExports(Items),
    ImportClause {
        phase: ImportPhase,
        name: Option<NodeId>,
        named_bindings: Option<NodeId>,
    },
    NamespaceImport(NodeId),
    NamespaceExport(NodeId),
    ExportAssignment(bool, NodeId),
    ExternalModuleReference(NodeId),
    ImportEqualsDeclaration(NodeId, bool, NodeId),
    ImportDeclaration(Option<NodeId>, NodeId, Option<NodeId>),
    ExportDeclaration(bool, Option<NodeId>, Option<NodeId>, Option<NodeId>),
    NamespaceExportDeclaration(NodeId),
    SingleParameter(NodeId),
    Decorator(NodeId),
    ThisParameter {
        name_stop: usize,
        ty: Option<NodeId>,
    },
    Parameter {
        modifiers: Option<Items>,
        dots: Option<NodeId>,
        name: NodeId,
        question: Option<NodeId>,
        ty: Option<NodeId>,
        init: Option<NodeId>,
    },
    ModifiedClassMember(Items, NodeId),
    ClassStaticBlockDeclaration(NodeId),
    Constructor(ObjectBody),
    PropertyDeclaration {
        name: NodeId,
        question: Option<Span>,
        bang: Option<NodeId>,
        ty: Option<NodeId>,
        init: Option<NodeId>,
    },
    ModifiedDeclaration(Items, NodeId, bool),
    ModifiedTypeMember(Items, NodeId),
    ModifiedParameter {
        modifiers: Items,
        value: NodeId,
    },
    TypeParameter {
        modifiers: Option<Items>,
        name: NodeId,
        constraint: Option<NodeId>,
        default_type: Option<NodeId>,
        expression: Option<NodeId>,
    },
}

pub struct Node {
    pub span: Span,
    pub context: Context,
    pub kind: Kind,
}

#[derive(Clone, Copy)]
pub struct Parsed {
    pub id: NodeId,
    pub span: Span,
}

pub struct Parser {
    pub mode: Mode,
    pub log: Trace,
    nodes: Vec<Node>,
}

impl Parser {
    pub(super) fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[must_use]
    pub fn empty(mode: Mode) -> Self {
        Self {
            mode,
            log: Trace::empty(),
            nodes: Vec::new(),
        }
    }

    pub fn push(&mut self, node: Node) -> Result<Parsed, ParseError> {
        let index = self.nodes.len();
        let Ok(_) = u32::try_from(index) else {
            return Err(ParseError::TooLarge);
        };
        let span = node.span;
        self.nodes.push(node);
        Ok(Parsed {
            id: NodeId(index),
            span,
        })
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

#[cfg(test)]
mod tests {
    use super::{Context, Kind, Node, NodeId, Parser};
    use crate::{Mode, Span};

    #[test]
    fn growth_preserves_earlier_spans_and_contexts() {
        let mut state = Parser::empty(Mode::Tsx);
        let mut context = Context::root();
        assert!(state.node(NodeId(0)).is_none());
        let Ok(first) = state.push(Node {
            span: Span { start: 5, stop: 6 },
            context,
            kind: Kind::Identifier,
        }) else {
            panic!("expected space for the first node")
        };
        context.allow_in = false;
        context.decorator = true;
        let Ok(second) = state.push(Node {
            span: Span { start: 8, stop: 13 },
            context,
            kind: Kind::Identifier,
        }) else {
            panic!("expected space for the second node")
        };
        let a = state.node(first.id).unwrap();
        let b = state.node(second.id).unwrap();
        assert_eq!((a.span.start, first.span.stop), (5, 6));
        assert_eq!((b.span.start, second.span.stop), (8, 13));
        assert!(a.context.allow_in && !a.context.decorator);
        assert!(!b.context.allow_in && b.context.decorator);
        assert!(state.node(NodeId(2)).is_none());
        assert_eq!(state.log.checkpoint(), 0);
    }
}
