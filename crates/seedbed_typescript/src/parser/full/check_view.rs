use super::check_stack::{Cursor, Edge, Handle, Role};
use super::source_file::SourceFile;
use super::{Context, DeclarationKind, Items, Kind, Node, NodeId, Parser};
use crate::text::Span;
use crate::token::TokenKind;

mod layouts;
mod part;
use part::{arena, virtual_header};

#[derive(Clone, Copy)]
pub enum Tag {
    SourceFile,
    EndOfFileToken,
    ExpressionStatement,
    Block,
    EmptyStatement,
    ModuleBlock,
    ModuleDeclaration,
    EnumDeclaration,
    EnumMember,
    VariableStatement,
    VariableDeclarationList,
    VariableDeclaration,
    IfStatement,
    LabeledStatement,
    BreakStatement,
    ContinueStatement,
    ReturnStatement,
    ThrowStatement,
    WithStatement,
    DebuggerStatement,
    WhileStatement,
    DoStatement,
    ForStatement,
    ForInStatement,
    ForOfStatement,
    AwaitKeyword,
    SwitchStatement,
    CaseBlock,
    CaseClause,
    DefaultClause,
    TryStatement,
    CatchClause,
    ImportSpecifier,
    ExportSpecifier,
    NamedImports,
    NamedExports,
    NamespaceImport,
    NamespaceExport,
    ImportClause,
    ImportDeclaration,
    ImportEqualsDeclaration,
    ExternalModuleReference,
    ExportDeclaration,
    NamespaceExportDeclaration,
    ExportAssignment,
    Identifier,
    PrivateIdentifier,
    QuestionDotToken,
    QuestionToken,
    StringKeyword,
    VoidKeyword,
    DeclareKeyword,
    AbstractKeyword,
    AccessorKeyword,
    AsyncKeyword,
    ConstKeyword,
    DefaultKeyword,
    ExportKeyword,
    OutKeyword,
    OverrideKeyword,
    PrivateKeyword,
    ProtectedKeyword,
    PublicKeyword,
    ReadonlyKeyword,
    StaticKeyword,
    NullKeyword,
    TrueKeyword,
    FalseKeyword,
    ThisKeyword,
    SuperKeyword,
    ImportKeyword,
    MetaProperty,
    NumericLiteral,
    BigIntLiteral,
    StringLiteral,
    RegularExpressionLiteral,
    NoSubstitutionTemplateLiteral,
    TemplateHead,
    TemplateMiddle,
    TemplateTail,
    TemplateExpression,
    TemplateSpan,
    TaggedTemplateExpression,
    TemplateLiteralType,
    TemplateLiteralTypeSpan,
    ElementAccessExpression,
    CallExpression,
    NewExpression,
    ExpressionWithTypeArguments,
    PropertyAccessExpression,
    NonNullExpression,
    ArrayLiteralExpression,
    OmittedExpression,
    TypeAliasDeclaration,
    TupleType,
    NamedTupleMember,
    OptionalType,
    RestType,
    IntrinsicKeyword,
    InterfaceDeclaration,
    HeritageClause,
    ClassDeclaration,
    ClassExpression,
    ClassStaticBlockDeclaration,
    SemicolonClassElement,
    Constructor,
    PropertyDeclaration,
    AnyKeyword,
    UnknownKeyword,
    NumberKeyword,
    BigIntKeyword,
    SymbolKeyword,
    BooleanKeyword,
    UndefinedKeyword,
    NeverKeyword,
    ObjectKeyword,
    ThisType,
    LiteralType,
    ParenthesizedType,
    TypePredicate,
    AssertsKeyword,
    TypeReference,
    QualifiedName,
    TypeQuery,
    ImportType,
    ImportAttribute,
    ImportAttributes,
    UnionType,
    IntersectionType,
    ConditionalType,
    InferType,
    TypeParameter,
    FunctionType,
    ConstructorType,
    ArrayType,
    IndexedAccessType,
    TypeOperator,
    JSDocNullableType,
    JSDocNonNullableType,
    JSDocAllType,
    JSDocUnknownType,
    JSDocOptionalType,
    JSDocVariadicType,
    JSDocFunctionType,
    JSDocNamepathType,
    FunctionDeclaration,
    FunctionExpression,
    MethodDeclaration,
    ArrowFunction,
    EqualsGreaterThanToken,
    Parameter,
    Decorator,
    CallSignature,
    ConstructSignature,
    PropertySignature,
    MethodSignature,
    IndexSignature,
    GetAccessor,
    SetAccessor,
    TypeLiteral,
    MappedType,
    JsxElement,
    JsxSelfClosingElement,
    JsxOpeningElement,
    JsxClosingElement,
    JsxAttributes,
    JsxText,
    JsxNamespacedName,
    JsxAttribute,
    JsxSpreadAttribute,
    JsxExpression,
    JsxFragment,
    JsxOpeningFragment,
    JsxClosingFragment,
    ParenthesizedExpression,
    BinaryExpression,
    ConditionalExpression,
    ColonToken,
    PrefixUnaryExpression,
    PostfixUnaryExpression,
    TypeAssertionExpression,
    AsExpression,
    SatisfiesExpression,
    DeleteExpression,
    TypeOfExpression,
    VoidExpression,
    AwaitExpression,
    YieldExpression,
    SpreadElement,
    ObjectLiteralExpression,
    ComputedPropertyName,
    PropertyAssignment,
    ShorthandPropertyAssignment,
    SpreadAssignment,
    ExclamationToken,
    ArrayBindingPattern,
    ObjectBindingPattern,
    BindingElement,
    DotDotDotToken,
    AsteriskAsteriskToken,
    AsteriskToken,
    SlashToken,
    PercentToken,
    PlusToken,
    MinusToken,
    LessThanLessThanToken,
    GreaterThanGreaterThanToken,
    GreaterThanGreaterThanGreaterThanToken,
    LessThanToken,
    GreaterThanToken,
    LessThanEqualsToken,
    GreaterThanEqualsToken,
    InstanceOfKeyword,
    InKeyword,
    EqualsEqualsToken,
    ExclamationEqualsToken,
    EqualsEqualsEqualsToken,
    ExclamationEqualsEqualsToken,
    AmpersandToken,
    CaretToken,
    BarToken,
    AmpersandAmpersandToken,
    BarBarToken,
    QuestionQuestionToken,
    CommaToken,
    EqualsToken,
    PlusEqualsToken,
    MinusEqualsToken,
    AsteriskEqualsToken,
    AsteriskAsteriskEqualsToken,
    SlashEqualsToken,
    PercentEqualsToken,
    LessThanLessThanEqualsToken,
    GreaterThanGreaterThanEqualsToken,
    GreaterThanGreaterThanGreaterThanEqualsToken,
    AmpersandEqualsToken,
    BarEqualsToken,
    CaretEqualsToken,
    AmpersandAmpersandEqualsToken,
    BarBarEqualsToken,
    QuestionQuestionEqualsToken,
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "The fields project the independent Full.Flags predicates"
)]
pub struct Flags {
    pub ambient: bool,
    pub optional_chain: bool,
    pub disallow_in: bool,
    pub yield_context: bool,
    pub decorator: bool,
    pub await_context: bool,
    pub disallow_conditional: bool,
    pub in_with: bool,
    pub dynamic: bool,
    pub import_meta: bool,
    pub namespace_keyword: bool,
    pub nested: bool,
    pub global: bool,
    pub declaration: Option<DeclarationKind>,
    pub missing: bool,
}

pub struct Header {
    pub tag: Tag,
    pub span: Span,
    pub flags: Flags,
}

fn context(c: Context) -> Flags {
    Flags {
        ambient: c.ambient,
        optional_chain: false,
        disallow_in: !c.allow_in,
        yield_context: c.yield_context,
        decorator: c.decorator,
        await_context: c.await_context,
        disallow_conditional: !c.allow_conditional_type,
        in_with: c.in_with_statement,
        dynamic: false,
        import_meta: false,
        namespace_keyword: false,
        nested: false,
        global: false,
        declaration: None,
        missing: false,
    }
}

fn root_flags(file: &SourceFile, source: bool) -> Flags {
    Flags {
        ambient: file.kind().ambient(),
        dynamic: source && file.possibly_contains_dynamic_import(),
        import_meta: source && file.possibly_contains_import_meta(),
        ..context(Context::root())
    }
}

fn ordinary(n: &Node) -> Option<Header> {
    layouts::ordinary(n)
}

#[must_use]
pub fn header(file: &SourceFile, h: Handle) -> Option<Header> {
    match h {
        Handle::Source => Some(Header {
            tag: Tag::SourceFile,
            span: file.span(),
            flags: root_flags(file, true),
        }),
        Handle::Eof => Some(Header {
            tag: Tag::EndOfFileToken,
            span: file.eof(),
            flags: root_flags(file, false),
        }),
        Handle::Arena(id) => part::arena_header(file.state(), id, false),
        Handle::Virtual { owner, part: 1 } => part::arena_header(file.state(), owner, true),
        Handle::Virtual { owner, part } => match file.node(owner) {
            Some(n) => virtual_header(n, part),
            None => None,
        },
    }
}

#[derive(Clone, Copy)]
pub enum Value<'a> {
    One(Option<Handle>),
    Many(Option<&'a Items>),
    Ambient(&'a Items),
    Singleton(Span, Handle),
    Token(Option<TokenKind>),
    Flag(bool),
    Derived,
}

pub struct Field<'a> {
    pub role: Role,
    pub value: Value<'a>,
}

fn one<'a>(role: usize, child: Option<Handle>) -> Field<'a> {
    Field {
        role: Role(role),
        value: Value::One(child),
    }
}

fn many(role: usize, list: Option<&Items>) -> Field<'_> {
    Field {
        role: Role(role),
        value: Value::Many(list),
    }
}

#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn handle(x: Option<NodeId>) -> Option<Handle> {
    let Some(i) = x else { return None };
    Some(Handle::Arena(i))
}

fn parameter<'a>(key: Handle, ty: Option<NodeId>, slot: usize) -> Option<Field<'a>> {
    match slot {
        0 => Some(many(2, None)),
        1 => Some(one(3, None)),
        2 => Some(one(4, Some(key))),
        3 => Some(one(5, None)),
        4 => Some(one(6, handle(ty))),
        5 => Some(one(7, None)),
        _ => None,
    }
}

fn direct(n: &Node, _owner: NodeId, slot: usize) -> Option<Field<'_>> {
    layouts::direct(n, slot)
}

fn identifier<'a>(slot: usize) -> Option<Field<'a>> {
    if slot == 0 {
        Some(Field {
            role: Role(9),
            value: Value::Derived,
        })
    } else {
        None
    }
}

#[must_use]
pub fn field(file: &SourceFile, h: Handle, slot: usize) -> Option<Field<'_>> {
    match h {
        Handle::Source => match slot {
            0 => Some(many(0, Some(file.statements()))),
            1 => Some(one(1, Some(Handle::Eof))),
            _ => None,
        },
        Handle::Eof => None,
        Handle::Arena(id) => arena(file.state(), id, slot),
        Handle::Virtual { part: 0, .. } => identifier(slot),
        Handle::Virtual { owner, part: 1 } => arena(file.state(), owner, slot),
        Handle::Virtual { .. } => None,
    }
}

fn member(xs: &Items, index: usize) -> Option<Handle> {
    if index < xs.values.len() {
        Some(Handle::Arena(xs.values[index]))
    } else {
        None
    }
}

fn element(value: Value<'_>, index: usize) -> Option<Handle> {
    match value {
        Value::Singleton(_, child) => {
            if index == 0 {
                Some(child)
            } else {
                None
            }
        }
        Value::One(child) => {
            if index == 0 {
                child
            } else {
                None
            }
        }
        Value::Many(Some(xs)) => member(xs, index),
        Value::Ambient(xs) => {
            if index < xs.values.len() {
                Some(Handle::Virtual {
                    owner: xs.values[index],
                    part: 1,
                })
            } else {
                None
            }
        }
        Value::Many(None) | Value::Token(_) | Value::Flag(_) | Value::Derived => None,
    }
}

#[must_use]
pub fn child(file: &SourceFile, h: Handle, slot: usize, index: usize) -> Option<Handle> {
    match field(file, h, slot) {
        Some(entry) => element(entry.value, index),
        None => None,
    }
}

pub struct ListMeta {
    pub span: Span,
    pub count: usize,
    pub trailing_comma: bool,
}

#[must_use]
pub fn items(file: &SourceFile, h: Handle, slot: usize) -> Option<ListMeta> {
    match field(file, h, slot) {
        Some(entry) => match entry.value {
            Value::Many(Some(xs)) | Value::Ambient(xs) => Some(ListMeta {
                span: xs.span,
                count: xs.values.len(),
                trailing_comma: xs.trailing_comma,
            }),
            Value::Singleton(span, _) => Some(ListMeta {
                span,
                count: 1,
                trailing_comma: false,
            }),
            Value::Many(None)
            | Value::One(_)
            | Value::Token(_)
            | Value::Flag(_)
            | Value::Derived => None,
        },
        None => None,
    }
}

fn comma_tag(tag: Tag) -> bool {
    matches!(tag, Tag::CommaToken)
}

#[must_use]
pub fn is_comma_token(file: &SourceFile, node: Handle) -> bool {
    if let Some(info) = header(file, node) {
        return comma_tag(info.tag);
    }
    false
}

#[must_use]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
pub fn next(file: &SourceFile, parent: Handle, mut cursor: Cursor) -> Option<Edge> {
    loop {
        let Some(entry) = field(file, parent, cursor.slot) else {
            return None;
        };
        if let Some(child) = element(entry.value, cursor.item) {
            return Some(Edge {
                child,
                role: entry.role,
                rest: Cursor {
                    slot: cursor.slot,
                    item: cursor.item + 1,
                },
            });
        }
        cursor.slot += 1;
        cursor.item = 0;
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/check_view_tests.rs"]
mod tests;
