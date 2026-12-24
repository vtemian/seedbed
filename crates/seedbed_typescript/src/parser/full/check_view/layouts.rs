use super::super::{ImportPhase, TypeOperator};
use super::{
    Field, Flags, Handle, Header, Items, Kind, Node, Role, Tag, TokenKind, Value, context, handle,
    many, one,
};

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
fn optional_many(role: usize, items: &Option<Items>) -> Field<'_> {
    match items {
        None => many(role, None),
        Some(xs) => many(role, Some(xs)),
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "Only the tokens in this Lean selector have tags")]
fn select_keyword_type(key: TokenKind) -> Option<Tag> {
    match key {
        TokenKind::KwAny => Some(Tag::AnyKeyword),
        TokenKind::KwUnknown => Some(Tag::UnknownKeyword),
        TokenKind::KwString => Some(Tag::StringKeyword),
        TokenKind::KwNumber => Some(Tag::NumberKeyword),
        TokenKind::KwBigint => Some(Tag::BigIntKeyword),
        TokenKind::KwSymbol => Some(Tag::SymbolKeyword),
        TokenKind::KwBoolean => Some(Tag::BooleanKeyword),
        TokenKind::KwUndefined => Some(Tag::UndefinedKeyword),
        TokenKind::KwNever => Some(Tag::NeverKeyword),
        TokenKind::KwObject => Some(Tag::ObjectKeyword),
        TokenKind::KwVoid => Some(Tag::VoidKeyword),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "Only the tokens in this Lean selector have tags")]
fn select_modifier(key: TokenKind) -> Option<Tag> {
    match key {
        TokenKind::KwAbstract => Some(Tag::AbstractKeyword),
        TokenKind::KwAccessor => Some(Tag::AccessorKeyword),
        TokenKind::KwAsync => Some(Tag::AsyncKeyword),
        TokenKind::KwConst => Some(Tag::ConstKeyword),
        TokenKind::KwDeclare => Some(Tag::DeclareKeyword),
        TokenKind::KwDefault => Some(Tag::DefaultKeyword),
        TokenKind::KwExport => Some(Tag::ExportKeyword),
        TokenKind::KwIn => Some(Tag::InKeyword),
        TokenKind::KwOut => Some(Tag::OutKeyword),
        TokenKind::KwOverride => Some(Tag::OverrideKeyword),
        TokenKind::KwPrivate => Some(Tag::PrivateKeyword),
        TokenKind::KwProtected => Some(Tag::ProtectedKeyword),
        TokenKind::KwPublic => Some(Tag::PublicKeyword),
        TokenKind::KwReadonly => Some(Tag::ReadonlyKeyword),
        TokenKind::KwStatic => Some(Tag::StaticKeyword),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "Only the tokens in this Lean selector have tags")]
fn select_operator(key: TokenKind) -> Option<Tag> {
    match key {
        TokenKind::Power => Some(Tag::AsteriskAsteriskToken),
        TokenKind::Star => Some(Tag::AsteriskToken),
        TokenKind::Slash => Some(Tag::SlashToken),
        TokenKind::Percent => Some(Tag::PercentToken),
        TokenKind::Plus => Some(Tag::PlusToken),
        TokenKind::Minus => Some(Tag::MinusToken),
        TokenKind::LeftShift => Some(Tag::LessThanLessThanToken),
        TokenKind::RightShift => Some(Tag::GreaterThanGreaterThanToken),
        TokenKind::UnsignedRightShift => Some(Tag::GreaterThanGreaterThanGreaterThanToken),
        TokenKind::Less => Some(Tag::LessThanToken),
        TokenKind::Greater => Some(Tag::GreaterThanToken),
        TokenKind::LessEqual => Some(Tag::LessThanEqualsToken),
        TokenKind::GreaterEqual => Some(Tag::GreaterThanEqualsToken),
        TokenKind::KwInstanceof => Some(Tag::InstanceOfKeyword),
        TokenKind::KwIn => Some(Tag::InKeyword),
        TokenKind::EqualEqual => Some(Tag::EqualsEqualsToken),
        TokenKind::NotEqual => Some(Tag::ExclamationEqualsToken),
        TokenKind::StrictEqual => Some(Tag::EqualsEqualsEqualsToken),
        TokenKind::StrictNotEqual => Some(Tag::ExclamationEqualsEqualsToken),
        TokenKind::Ampersand => Some(Tag::AmpersandToken),
        TokenKind::Caret => Some(Tag::CaretToken),
        TokenKind::Bar => Some(Tag::BarToken),
        TokenKind::LogicalAnd => Some(Tag::AmpersandAmpersandToken),
        TokenKind::LogicalOr => Some(Tag::BarBarToken),
        TokenKind::Nullish => Some(Tag::QuestionQuestionToken),
        TokenKind::Comma => Some(Tag::CommaToken),
        TokenKind::Equal => Some(Tag::EqualsToken),
        TokenKind::PlusAssign => Some(Tag::PlusEqualsToken),
        TokenKind::MinusAssign => Some(Tag::MinusEqualsToken),
        TokenKind::StarAssign => Some(Tag::AsteriskEqualsToken),
        TokenKind::PowerAssign => Some(Tag::AsteriskAsteriskEqualsToken),
        TokenKind::SlashAssign => Some(Tag::SlashEqualsToken),
        TokenKind::PercentAssign => Some(Tag::PercentEqualsToken),
        TokenKind::LeftShiftAssign => Some(Tag::LessThanLessThanEqualsToken),
        TokenKind::RightShiftAssign => Some(Tag::GreaterThanGreaterThanEqualsToken),
        TokenKind::UnsignedRightShiftAssign => Some(Tag::GreaterThanGreaterThanGreaterThanEqualsToken),
        TokenKind::AmpersandAssign => Some(Tag::AmpersandEqualsToken),
        TokenKind::BarAssign => Some(Tag::BarEqualsToken),
        TokenKind::CaretAssign => Some(Tag::CaretEqualsToken),
        TokenKind::LogicalAndAssign => Some(Tag::AmpersandAmpersandEqualsToken),
        TokenKind::LogicalOrAssign => Some(Tag::BarBarEqualsToken),
        TokenKind::NullishAssign => Some(Tag::QuestionQuestionEqualsToken),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_0(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::Identifier => Some(Header { tag: Tag::Identifier, span: n.span, flags: context(n.context) }),
        Kind::PrivateIdentifier => Some(Header { tag: Tag::PrivateIdentifier, span: n.span, flags: context(n.context) }),
        Kind::ThisKeyword => Some(Header { tag: Tag::ThisKeyword, span: n.span, flags: context(n.context) }),
        Kind::IntrinsicKeyword => Some(Header { tag: Tag::IntrinsicKeyword, span: n.span, flags: context(n.context) }),
        Kind::ThisType => Some(Header { tag: Tag::ThisType, span: n.span, flags: context(n.context) }),
        Kind::AssertsKeyword => Some(Header { tag: Tag::AssertsKeyword, span: n.span, flags: context(n.context) }),
        Kind::ImportAttribute(..) => Some(Header { tag: Tag::ImportAttribute, span: n.span, flags: context(n.context) }),
        Kind::ImportAttributes(..) => Some(Header { tag: Tag::ImportAttributes, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_1(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::ImportType { .. } => Some(Header { tag: Tag::ImportType, span: n.span, flags: context(n.context) }),
        Kind::MappedType { .. } => Some(Header { tag: Tag::MappedType, span: n.span, flags: context(n.context) }),
        Kind::TypePredicate { .. } => Some(Header { tag: Tag::TypePredicate, span: n.span, flags: context(n.context) }),
        Kind::JsDocFunctionType(..) => Some(Header { tag: Tag::JSDocFunctionType, span: n.span, flags: context(n.context) }),
        Kind::JsDocParameter(..) => Some(Header { tag: Tag::Parameter, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_2(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::JsDocVariadicType(..) => Some(Header { tag: Tag::JSDocVariadicType, span: n.span, flags: context(n.context) }),
        Kind::JsDocOptionalType(..) => Some(Header { tag: Tag::JSDocOptionalType, span: n.span, flags: context(n.context) }),
        Kind::ModuleDeclaration { name: _, body: _, namespace_keyword: p2, nested_namespace: p3, global_augmentation: p4 } => Some(Header { tag: Tag::ModuleDeclaration, span: n.span, flags: Flags { namespace_keyword: *p2, nested: *p3, global: *p4, ..context(n.context) } }),
        Kind::ModuleBlock(..) => Some(Header { tag: Tag::ModuleBlock, span: n.span, flags: context(n.context) }),
        Kind::EnumDeclaration(..) => Some(Header { tag: Tag::EnumDeclaration, span: n.span, flags: context(n.context) }),
        Kind::EnumMember(..) => Some(Header { tag: Tag::EnumMember, span: n.span, flags: context(n.context) }),
        Kind::TypeReference(..) => Some(Header { tag: Tag::TypeReference, span: n.span, flags: context(n.context) }),
        Kind::TypeQuery(..) => Some(Header { tag: Tag::TypeQuery, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn ordinary_3(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::AsyncKeyword => Some(Header { tag: Tag::AsyncKeyword, span: n.span, flags: context(n.context) }),
        Kind::KeywordType(p0) => {
            let Some(tag) = select_keyword_type(*p0) else { return None };
            Some(Header { tag, span: n.span, flags: context(n.context) })
        },
        Kind::TypeOperator(..) => Some(Header { tag: Tag::TypeOperator, span: n.span, flags: context(n.context) }),
        Kind::Modifier(p0) => {
            let Some(tag) = select_modifier(*p0) else { return None };
            Some(Header { tag, span: n.span, flags: context(n.context) })
        },
        Kind::SuperKeyword => Some(Header { tag: Tag::SuperKeyword, span: n.span, flags: context(n.context) }),
        Kind::NullKeyword => Some(Header { tag: Tag::NullKeyword, span: n.span, flags: context(n.context) }),
        Kind::TrueKeyword => Some(Header { tag: Tag::TrueKeyword, span: n.span, flags: context(n.context) }),
        Kind::FalseKeyword => Some(Header { tag: Tag::FalseKeyword, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_4(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::NoSubstitutionTemplateLiteral => Some(Header { tag: Tag::NoSubstitutionTemplateLiteral, span: n.span, flags: context(n.context) }),
        Kind::TemplateHead => Some(Header { tag: Tag::TemplateHead, span: n.span, flags: context(n.context) }),
        Kind::TemplateMiddle => Some(Header { tag: Tag::TemplateMiddle, span: n.span, flags: context(n.context) }),
        Kind::TemplateTail => Some(Header { tag: Tag::TemplateTail, span: n.span, flags: context(n.context) }),
        Kind::TemplateExpression(..) => Some(Header { tag: Tag::TemplateExpression, span: n.span, flags: context(n.context) }),
        Kind::TemplateSpan(..) => Some(Header { tag: Tag::TemplateSpan, span: n.span, flags: context(n.context) }),
        Kind::TemplateLiteralType(..) => Some(Header { tag: Tag::TemplateLiteralType, span: n.span, flags: context(n.context) }),
        Kind::TemplateLiteralTypeSpan(..) => Some(Header { tag: Tag::TemplateLiteralTypeSpan, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_5(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::LiteralType(..) => Some(Header { tag: Tag::LiteralType, span: n.span, flags: context(n.context) }),
        Kind::ArrayType(..) => Some(Header { tag: Tag::ArrayType, span: n.span, flags: context(n.context) }),
        Kind::IndexedAccessType(..) => Some(Header { tag: Tag::IndexedAccessType, span: n.span, flags: context(n.context) }),
        Kind::JsDocNullableType(..) => Some(Header { tag: Tag::JSDocNullableType, span: n.span, flags: context(n.context) }),
        Kind::OptionalType(..) => Some(Header { tag: Tag::OptionalType, span: n.span, flags: context(n.context) }),
        Kind::RestType(..) => Some(Header { tag: Tag::RestType, span: n.span, flags: context(n.context) }),
        Kind::NamedTupleMember { .. } => Some(Header { tag: Tag::NamedTupleMember, span: n.span, flags: context(n.context) }),
        Kind::JsDocNonNullableType(..) => Some(Header { tag: Tag::JSDocNonNullableType, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_6(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::InferType(..) => Some(Header { tag: Tag::InferType, span: n.span, flags: context(n.context) }),
        Kind::TypeAssertionExpression(..) => Some(Header { tag: Tag::TypeAssertionExpression, span: n.span, flags: context(n.context) }),
        Kind::PrefixUnaryExpression { .. } => Some(Header { tag: Tag::PrefixUnaryExpression, span: n.span, flags: context(n.context) }),
        Kind::PostfixUnaryExpression { .. } => Some(Header { tag: Tag::PostfixUnaryExpression, span: n.span, flags: context(n.context) }),
        Kind::AwaitExpression(..) => Some(Header { tag: Tag::AwaitExpression, span: n.span, flags: context(n.context) }),
        Kind::DeleteExpression(..) => Some(Header { tag: Tag::DeleteExpression, span: n.span, flags: context(n.context) }),
        Kind::TypeOfExpression(..) => Some(Header { tag: Tag::TypeOfExpression, span: n.span, flags: context(n.context) }),
        Kind::VoidExpression(..) => Some(Header { tag: Tag::VoidExpression, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_7(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::NumericLiteral => Some(Header { tag: Tag::NumericLiteral, span: n.span, flags: context(n.context) }),
        Kind::BigIntLiteral => Some(Header { tag: Tag::BigIntLiteral, span: n.span, flags: context(n.context) }),
        Kind::StringLiteral { .. } => Some(Header { tag: Tag::StringLiteral, span: n.span, flags: context(n.context) }),
        Kind::RegularExpressionLiteral => Some(Header { tag: Tag::RegularExpressionLiteral, span: n.span, flags: context(n.context) }),
        Kind::EmptyStatement => Some(Header { tag: Tag::EmptyStatement, span: n.span, flags: context(n.context) }),
        Kind::ReturnStatement(..) => Some(Header { tag: Tag::ReturnStatement, span: n.span, flags: context(n.context) }),
        Kind::ThrowStatement(..) => Some(Header { tag: Tag::ThrowStatement, span: n.span, flags: context(n.context) }),
        Kind::ExpressionStatement(..) => Some(Header { tag: Tag::ExpressionStatement, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_8(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::IfStatement(..) => Some(Header { tag: Tag::IfStatement, span: n.span, flags: context(n.context) }),
        Kind::WithStatement(..) => Some(Header { tag: Tag::WithStatement, span: n.span, flags: context(n.context) }),
        Kind::LabeledStatement(..) => Some(Header { tag: Tag::LabeledStatement, span: n.span, flags: context(n.context) }),
        Kind::WhileStatement(..) => Some(Header { tag: Tag::WhileStatement, span: n.span, flags: context(n.context) }),
        Kind::DoStatement(..) => Some(Header { tag: Tag::DoStatement, span: n.span, flags: context(n.context) }),
        Kind::ForStatement(..) => Some(Header { tag: Tag::ForStatement, span: n.span, flags: context(n.context) }),
        Kind::ForInStatement(..) => Some(Header { tag: Tag::ForInStatement, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_9(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::SwitchStatement(..) => Some(Header { tag: Tag::SwitchStatement, span: n.span, flags: context(n.context) }),
        Kind::CaseBlock(..) => Some(Header { tag: Tag::CaseBlock, span: n.span, flags: context(n.context) }),
        Kind::CaseClause(..) => Some(Header { tag: Tag::CaseClause, span: n.span, flags: context(n.context) }),
        Kind::DefaultClause(..) => Some(Header { tag: Tag::DefaultClause, span: n.span, flags: context(n.context) }),
        Kind::TryStatement(..) => Some(Header { tag: Tag::TryStatement, span: n.span, flags: context(n.context) }),
        Kind::CatchClause(..) => Some(Header { tag: Tag::CatchClause, span: n.span, flags: context(n.context) }),
        Kind::BreakStatement(..) => Some(Header { tag: Tag::BreakStatement, span: n.span, flags: context(n.context) }),
        Kind::ContinueStatement(..) => Some(Header { tag: Tag::ContinueStatement, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_10(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::DebuggerStatement => Some(Header { tag: Tag::DebuggerStatement, span: n.span, flags: context(n.context) }),
        Kind::YieldExpression(..) => Some(Header { tag: Tag::YieldExpression, span: n.span, flags: context(n.context) }),
        Kind::BinaryExpression(..) => Some(Header { tag: Tag::BinaryExpression, span: n.span, flags: context(n.context) }),
        Kind::AsExpression(..) => Some(Header { tag: Tag::AsExpression, span: n.span, flags: context(n.context) }),
        Kind::SatisfiesExpression(..) => Some(Header { tag: Tag::SatisfiesExpression, span: n.span, flags: context(n.context) }),
        Kind::ConditionalExpression(..) => Some(Header { tag: Tag::ConditionalExpression, span: n.span, flags: context(n.context) }),
        Kind::ConditionalType(..) => Some(Header { tag: Tag::ConditionalType, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_11(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::EqualsGreaterThanToken => Some(Header { tag: Tag::EqualsGreaterThanToken, span: n.span, flags: context(n.context) }),
        Kind::IndexSignature(..) => Some(Header { tag: Tag::IndexSignature, span: n.span, flags: context(n.context) }),
        Kind::CallSignature(..) => Some(Header { tag: Tag::CallSignature, span: n.span, flags: context(n.context) }),
        Kind::ConstructSignature(..) => Some(Header { tag: Tag::ConstructSignature, span: n.span, flags: context(n.context) }),
        Kind::GetAccessor(..) => Some(Header { tag: Tag::GetAccessor, span: n.span, flags: context(n.context) }),
        Kind::SetAccessor(..) => Some(Header { tag: Tag::SetAccessor, span: n.span, flags: context(n.context) }),
        Kind::TypeAliasDeclaration(..) => Some(Header { tag: Tag::TypeAliasDeclaration, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_12(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::FunctionType { .. } => Some(Header { tag: Tag::FunctionType, span: n.span, flags: context(n.context) }),
        Kind::SemicolonClassElement => Some(Header { tag: Tag::SemicolonClassElement, span: n.span, flags: context(n.context) }),
        Kind::OmittedExpression => Some(Header { tag: Tag::OmittedExpression, span: n.span, flags: context(n.context) }),
        Kind::SpreadElement(..) => Some(Header { tag: Tag::SpreadElement, span: n.span, flags: context(n.context) }),
        Kind::SpreadAssignment(..) => Some(Header { tag: Tag::SpreadAssignment, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_13(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::Block(..) => Some(Header { tag: Tag::Block, span: n.span, flags: context(n.context) }),
        Kind::ArrayLiteralExpression(..) => Some(Header { tag: Tag::ArrayLiteralExpression, span: n.span, flags: context(n.context) }),
        Kind::ObjectLiteralExpression(..) => Some(Header { tag: Tag::ObjectLiteralExpression, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_14(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::TupleType(..) => Some(Header { tag: Tag::TupleType, span: n.span, flags: context(n.context) }),
        Kind::IntersectionType(..) => Some(Header { tag: Tag::IntersectionType, span: n.span, flags: context(n.context) }),
        Kind::UnionType(..) => Some(Header { tag: Tag::UnionType, span: n.span, flags: context(n.context) }),
        Kind::TypeLiteral(..) => Some(Header { tag: Tag::TypeLiteral, span: n.span, flags: context(n.context) }),
        Kind::MethodSignature(..) => Some(Header { tag: Tag::MethodSignature, span: n.span, flags: context(n.context) }),
        Kind::PropertySignature(..) => Some(Header { tag: Tag::PropertySignature, span: n.span, flags: context(n.context) }),
        Kind::ArrayBindingPattern(..) => Some(Header { tag: Tag::ArrayBindingPattern, span: n.span, flags: context(n.context) }),
        Kind::ObjectBindingPattern(..) => Some(Header { tag: Tag::ObjectBindingPattern, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_15(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::ComputedPropertyName(..) => Some(Header { tag: Tag::ComputedPropertyName, span: n.span, flags: context(n.context) }),
        Kind::ParenthesizedExpression(..) => Some(Header { tag: Tag::ParenthesizedExpression, span: n.span, flags: context(n.context) }),
        Kind::ParenthesizedType(..) => Some(Header { tag: Tag::ParenthesizedType, span: n.span, flags: context(n.context) }),
        Kind::VariableStatement(..) => Some(Header { tag: Tag::VariableStatement, span: n.span, flags: context(n.context) }),
        Kind::VariableDeclarationList(p0, _, p2) => Some(Header { tag: Tag::VariableDeclarationList, span: n.span, flags: Flags { declaration: Some(*p0), missing: *p2, ..context(n.context) } }),
        Kind::VariableDeclaration { .. } => Some(Header { tag: Tag::VariableDeclaration, span: n.span, flags: context(n.context) }),
        Kind::BindingElement { .. } => Some(Header { tag: Tag::BindingElement, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_16(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::DotDotDotToken => Some(Header { tag: Tag::DotDotDotToken, span: n.span, flags: context(n.context) }),
        Kind::ExclamationToken => Some(Header { tag: Tag::ExclamationToken, span: n.span, flags: context(n.context) }),
        Kind::QuestionToken => Some(Header { tag: Tag::QuestionToken, span: n.span, flags: context(n.context) }),
        Kind::ColonToken => Some(Header { tag: Tag::ColonToken, span: n.span, flags: context(n.context) }),
        Kind::ReadonlyKeyword => Some(Header { tag: Tag::ReadonlyKeyword, span: n.span, flags: context(n.context) }),
        Kind::PlusToken => Some(Header { tag: Tag::PlusToken, span: n.span, flags: context(n.context) }),
        Kind::MinusToken => Some(Header { tag: Tag::MinusToken, span: n.span, flags: context(n.context) }),
        Kind::JsDocAllType => Some(Header { tag: Tag::JSDocAllType, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn ordinary_17(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::JsDocUnknownType => Some(Header { tag: Tag::JSDocUnknownType, span: n.span, flags: context(n.context) }),
        Kind::JsDocNamepathType => Some(Header { tag: Tag::JSDocNamepathType, span: n.span, flags: context(n.context) }),
        Kind::Operator(p0) => {
            let Some(tag) = select_operator(*p0) else { return None };
            Some(Header { tag, span: n.span, flags: context(n.context) })
        },
        Kind::ImportKeyword => Some(Header { tag: Tag::ImportKeyword, span: n.span, flags: context(n.context) }),
        Kind::MetaProperty { .. } => Some(Header { tag: Tag::MetaProperty, span: n.span, flags: context(n.context) }),
        Kind::QualifiedName { .. } => Some(Header { tag: Tag::QualifiedName, span: n.span, flags: context(n.context) }),
        Kind::JsxOpeningElement(..) => Some(Header { tag: Tag::JsxOpeningElement, span: n.span, flags: context(n.context) }),
        Kind::JsxSelfClosingElement(..) => Some(Header { tag: Tag::JsxSelfClosingElement, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_18(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::JsxElement(..) => Some(Header { tag: Tag::JsxElement, span: n.span, flags: context(n.context) }),
        Kind::JsxFragment(..) => Some(Header { tag: Tag::JsxFragment, span: n.span, flags: context(n.context) }),
        Kind::JsxExpression(..) => Some(Header { tag: Tag::JsxExpression, span: n.span, flags: context(n.context) }),
        Kind::JsxAttributes(..) => Some(Header { tag: Tag::JsxAttributes, span: n.span, flags: context(n.context) }),
        Kind::JsxAttribute(..) => Some(Header { tag: Tag::JsxAttribute, span: n.span, flags: context(n.context) }),
        Kind::JsxSpreadAttribute(..) => Some(Header { tag: Tag::JsxSpreadAttribute, span: n.span, flags: context(n.context) }),
        Kind::JsxText(..) => Some(Header { tag: Tag::JsxText, span: n.span, flags: context(n.context) }),
        Kind::JsxOpeningFragment => Some(Header { tag: Tag::JsxOpeningFragment, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_19(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::JsxClosingFragment => Some(Header { tag: Tag::JsxClosingFragment, span: n.span, flags: context(n.context) }),
        Kind::JsxNamespacedName { .. } => Some(Header { tag: Tag::JsxNamespacedName, span: n.span, flags: context(n.context) }),
        Kind::PropertyAccessExpression { .. } => Some(Header { tag: Tag::PropertyAccessExpression, span: n.span, flags: context(n.context) }),
        Kind::ElementAccessExpression(..) => Some(Header { tag: Tag::ElementAccessExpression, span: n.span, flags: context(n.context) }),
        Kind::QuestionDotToken => Some(Header { tag: Tag::QuestionDotToken, span: n.span, flags: context(n.context) }),
        Kind::NonNullExpression(..) => Some(Header { tag: Tag::NonNullExpression, span: n.span, flags: context(n.context) }),
        Kind::ClassDeclaration(..) => Some(Header { tag: Tag::ClassDeclaration, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_20(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::ClassExpression(..) => Some(Header { tag: Tag::ClassExpression, span: n.span, flags: context(n.context) }),
        Kind::InterfaceDeclaration(..) => Some(Header { tag: Tag::InterfaceDeclaration, span: n.span, flags: context(n.context) }),
        Kind::HeritageClause(..) => Some(Header { tag: Tag::HeritageClause, span: n.span, flags: context(n.context) }),
        Kind::HeritageBase(..) => Some(Header { tag: Tag::ExpressionWithTypeArguments, span: n.span, flags: context(n.context) }),
        Kind::ExpressionWithTypeArguments(..) => Some(Header { tag: Tag::ExpressionWithTypeArguments, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_21(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::JsxClosingElement(..) => Some(Header { tag: Tag::JsxClosingElement, span: n.span, flags: context(n.context) }),
        Kind::ImportSpecifier { .. } => Some(Header { tag: Tag::ImportSpecifier, span: n.span, flags: context(n.context) }),
        Kind::ExportSpecifier { .. } => Some(Header { tag: Tag::ExportSpecifier, span: n.span, flags: context(n.context) }),
        Kind::NamedImports(..) => Some(Header { tag: Tag::NamedImports, span: n.span, flags: context(n.context) }),
        Kind::NamedExports(..) => Some(Header { tag: Tag::NamedExports, span: n.span, flags: context(n.context) }),
        Kind::ImportClause { .. } => Some(Header { tag: Tag::ImportClause, span: n.span, flags: context(n.context) }),
        Kind::NamespaceImport(..) => Some(Header { tag: Tag::NamespaceImport, span: n.span, flags: context(n.context) }),
        Kind::NamespaceExport(..) => Some(Header { tag: Tag::NamespaceExport, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_22(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::ExportAssignment(..) => Some(Header { tag: Tag::ExportAssignment, span: n.span, flags: context(n.context) }),
        Kind::ExternalModuleReference(..) => Some(Header { tag: Tag::ExternalModuleReference, span: n.span, flags: context(n.context) }),
        Kind::ImportEqualsDeclaration(..) => Some(Header { tag: Tag::ImportEqualsDeclaration, span: n.span, flags: context(n.context) }),
        Kind::ImportDeclaration(..) => Some(Header { tag: Tag::ImportDeclaration, span: n.span, flags: context(n.context) }),
        Kind::ExportDeclaration(..) => Some(Header { tag: Tag::ExportDeclaration, span: n.span, flags: context(n.context) }),
        Kind::NamespaceExportDeclaration(..) => Some(Header { tag: Tag::NamespaceExportDeclaration, span: n.span, flags: context(n.context) }),
        Kind::SingleParameter(..) => Some(Header { tag: Tag::Parameter, span: n.span, flags: context(n.context) }),
        Kind::Decorator(..) => Some(Header { tag: Tag::Decorator, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_23(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::Parameter { .. } => Some(Header { tag: Tag::Parameter, span: n.span, flags: context(n.context) }),
        Kind::ClassStaticBlockDeclaration(..) => Some(Header { tag: Tag::ClassStaticBlockDeclaration, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn ordinary_24(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::TypeParameter { .. } => Some(Header { tag: Tag::TypeParameter, span: n.span, flags: context(n.context) }),
        _ => None,
    }
}

#[rustfmt::skip]
pub(super) fn ordinary(n: &Node) -> Option<Header> {
    match &n.kind {
        Kind::Identifier | Kind::PrivateIdentifier | Kind::ThisKeyword | Kind::IntrinsicKeyword
        | Kind::ThisType | Kind::AssertsKeyword | Kind::ImportAttribute(..) | Kind::ImportAttributes(..) => ordinary_0(n),
        Kind::ImportType { .. } | Kind::MappedType { .. } | Kind::TypePredicate { .. }
        | Kind::JsDocFunctionType(..) | Kind::JsDocParameter(..) => ordinary_1(n),
        Kind::JsDocVariadicType(..) | Kind::JsDocOptionalType(..) | Kind::ModuleDeclaration { .. }
        | Kind::ModuleBlock(..) | Kind::EnumDeclaration(..) | Kind::EnumMember(..)
        | Kind::TypeReference(..) | Kind::TypeQuery(..) => ordinary_2(n),
        Kind::AsyncKeyword | Kind::KeywordType(..) | Kind::TypeOperator(..) | Kind::Modifier(..)
        | Kind::SuperKeyword | Kind::NullKeyword | Kind::TrueKeyword | Kind::FalseKeyword => ordinary_3(n),
        Kind::NoSubstitutionTemplateLiteral | Kind::TemplateHead | Kind::TemplateMiddle
        | Kind::TemplateTail | Kind::TemplateExpression(..) | Kind::TemplateSpan(..)
        | Kind::TemplateLiteralType(..) | Kind::TemplateLiteralTypeSpan(..) => ordinary_4(n),
        Kind::LiteralType(..) | Kind::ArrayType(..) | Kind::IndexedAccessType(..)
        | Kind::JsDocNullableType(..) | Kind::OptionalType(..) | Kind::RestType(..)
        | Kind::NamedTupleMember { .. } | Kind::JsDocNonNullableType(..) => ordinary_5(n),
        Kind::InferType(..) | Kind::TypeAssertionExpression(..) | Kind::PrefixUnaryExpression { .. }
        | Kind::PostfixUnaryExpression { .. } | Kind::AwaitExpression(..) | Kind::DeleteExpression(..)
        | Kind::TypeOfExpression(..) | Kind::VoidExpression(..) => ordinary_6(n),
        Kind::NumericLiteral | Kind::BigIntLiteral | Kind::StringLiteral { .. }
        | Kind::RegularExpressionLiteral | Kind::EmptyStatement | Kind::ReturnStatement(..)
        | Kind::ThrowStatement(..) | Kind::ExpressionStatement(..) => ordinary_7(n),
        Kind::IfStatement(..) | Kind::WithStatement(..) | Kind::LabeledStatement(..)
        | Kind::WhileStatement(..) | Kind::DoStatement(..) | Kind::ForStatement(..)
        | Kind::ForInStatement(..) => ordinary_8(n),
        Kind::SwitchStatement(..) | Kind::CaseBlock(..) | Kind::CaseClause(..) | Kind::DefaultClause(..)
        | Kind::TryStatement(..) | Kind::CatchClause(..) | Kind::BreakStatement(..)
        | Kind::ContinueStatement(..) => ordinary_9(n),
        Kind::DebuggerStatement | Kind::YieldExpression(..) | Kind::BinaryExpression(..)
        | Kind::AsExpression(..) | Kind::SatisfiesExpression(..) | Kind::ConditionalExpression(..)
        | Kind::ConditionalType(..) => ordinary_10(n),
        Kind::EqualsGreaterThanToken | Kind::IndexSignature(..) | Kind::CallSignature(..)
        | Kind::ConstructSignature(..) | Kind::GetAccessor(..) | Kind::SetAccessor(..)
        | Kind::TypeAliasDeclaration(..) => ordinary_11(n),
        Kind::FunctionType { .. } | Kind::SemicolonClassElement | Kind::OmittedExpression
        | Kind::SpreadElement(..) | Kind::SpreadAssignment(..) => ordinary_12(n),
        Kind::Block(..) | Kind::ArrayLiteralExpression(..) | Kind::ObjectLiteralExpression(..) => ordinary_13(n),
        Kind::TupleType(..) | Kind::IntersectionType(..) | Kind::UnionType(..) | Kind::TypeLiteral(..)
        | Kind::MethodSignature(..) | Kind::PropertySignature(..) | Kind::ArrayBindingPattern(..)
        | Kind::ObjectBindingPattern(..) => ordinary_14(n),
        Kind::ComputedPropertyName(..) | Kind::ParenthesizedExpression(..) | Kind::ParenthesizedType(..)
        | Kind::VariableStatement(..) | Kind::VariableDeclarationList(..)
        | Kind::VariableDeclaration { .. } | Kind::BindingElement { .. } => ordinary_15(n),
        Kind::DotDotDotToken | Kind::ExclamationToken | Kind::QuestionToken | Kind::ColonToken
        | Kind::ReadonlyKeyword | Kind::PlusToken | Kind::MinusToken | Kind::JsDocAllType => ordinary_16(n),
        Kind::JsDocUnknownType | Kind::JsDocNamepathType | Kind::Operator(..) | Kind::ImportKeyword
        | Kind::MetaProperty { .. } | Kind::QualifiedName { .. } | Kind::JsxOpeningElement(..)
        | Kind::JsxSelfClosingElement(..) => ordinary_17(n),
        Kind::JsxElement(..) | Kind::JsxFragment(..) | Kind::JsxExpression(..) | Kind::JsxAttributes(..)
        | Kind::JsxAttribute(..) | Kind::JsxSpreadAttribute(..) | Kind::JsxText(..)
        | Kind::JsxOpeningFragment => ordinary_18(n),
        Kind::JsxClosingFragment | Kind::JsxNamespacedName { .. } | Kind::PropertyAccessExpression { .. }
        | Kind::ElementAccessExpression(..) | Kind::QuestionDotToken | Kind::NonNullExpression(..)
        | Kind::ClassDeclaration(..) => ordinary_19(n),
        Kind::ClassExpression(..) | Kind::InterfaceDeclaration(..) | Kind::HeritageClause(..)
        | Kind::HeritageBase(..) | Kind::ExpressionWithTypeArguments(..) => ordinary_20(n),
        Kind::JsxClosingElement(..) | Kind::ImportSpecifier { .. } | Kind::ExportSpecifier { .. }
        | Kind::NamedImports(..) | Kind::NamedExports(..) | Kind::ImportClause { .. }
        | Kind::NamespaceImport(..) | Kind::NamespaceExport(..) => ordinary_21(n),
        Kind::ExportAssignment(..) | Kind::ExternalModuleReference(..)
        | Kind::ImportEqualsDeclaration(..) | Kind::ImportDeclaration(..) | Kind::ExportDeclaration(..)
        | Kind::NamespaceExportDeclaration(..) | Kind::SingleParameter(..) | Kind::Decorator(..) => ordinary_22(n),
        Kind::Parameter { .. } | Kind::ClassStaticBlockDeclaration(..) => ordinary_23(n),
        Kind::TypeParameter { .. } => ordinary_24(n),
        Kind::TypeOfImport(..) | Kind::MissingTypeReference | Kind::JsDocFunctionReference
        | Kind::ForOfStatement(..) | Kind::SimpleArrow { .. } | Kind::ParenArrow { .. }
        | Kind::FunctionDeclaration(..) | Kind::FunctionExpression(..) | Kind::ConstructorType { .. }
        | Kind::PropertyAssignment(..) | Kind::ShorthandPropertyAssignment(..) | Kind::ValueGetter(..)
        | Kind::ValueSetter(..) | Kind::MethodDeclaration(..) | Kind::LoopDeclarations(..)
        | Kind::Optional(..) | Kind::CallExpression(..) | Kind::TaggedTemplateExpression(..)
        | Kind::NewExpression(..) | Kind::ThisParameter { .. } | Kind::ModifiedClassMember(..)
        | Kind::Constructor(..) | Kind::PropertyDeclaration { .. } | Kind::ModifiedDeclaration(..)
        | Kind::ModifiedTypeMember(..) | Kind::ModifiedParameter { .. } => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_0(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::Identifier => match slot {
            0 => Some(Field { role: Role(9), value: Value::Derived }),
            _ => None,
        },
        Kind::PrivateIdentifier => match slot {
            0 => Some(Field { role: Role(9), value: Value::Derived }),
            _ => None,
        },
        Kind::ImportAttribute(p0, p1) => match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(77, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::ImportAttributes(p0, p1, p2) => match slot {
            0 => Some(Field { role: Role(68), value: Value::Token(Some(if *p0 { TokenKind::KwAssert } else { TokenKind::KwWith })) }),
            1 => Some(many(47, Some(p1))),
            2 => Some(Field { role: Role(29), value: Value::Flag(*p2) }),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_1(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::ImportType { argument: p0, attributes: p1, qualifier: p2, arguments: p3 } => match slot {
            0 => Some(one(75, Some(Handle::Arena(*p0)))),
            1 => Some(one(53, handle(*p1))),
            2 => Some(one(76, handle(*p2))),
            3 => Some(optional_many(12, p3)),
            4 => Some(Field { role: Role(18), value: Value::Flag(false) }),
            _ => None,
        },
        Kind::MappedType { readonly: p0, parameter: p1, name: p2, question: p3, ty: p4, members: p5 } => match slot {
            0 => Some(one(90, handle(*p0))),
            1 => Some(one(82, Some(Handle::Arena(*p1)))),
            2 => Some(one(91, handle(*p2))),
            3 => Some(one(5, handle(*p3))),
            4 => Some(one(6, handle(*p4))),
            5 => Some(many(8, Some(p5))),
            _ => None,
        },
        Kind::TypePredicate { modifier: p0, subject: p1, ty: p2 } => match slot {
            0 => Some(one(70, handle(*p0))),
            1 => Some(one(71, Some(Handle::Arena(*p1)))),
            2 => Some(one(6, handle(*p2))),
            _ => None,
        },
        Kind::JsDocFunctionType(p0, p1) => match slot {
            0 => Some(many(20, Some(p0))),
            1 => Some(one(6, handle(*p1))),
            2 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::JsDocParameter(p0, p1) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(3, None)),
            2 => Some(one(4, handle(*p0))),
            3 => Some(one(5, None)),
            4 => Some(one(6, Some(Handle::Arena(*p1)))),
            5 => Some(one(7, None)),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_2(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::JsDocVariadicType(p0) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::JsDocOptionalType(p0) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ModuleDeclaration { name: p0, body: p1, namespace_keyword: _, nested_namespace: _, global_augmentation: _ } => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(one(21, handle(*p1))),
            _ => None,
        },
        Kind::ModuleBlock(p0) => match slot {
            0 => Some(many(0, Some(p0))),
            _ => None,
        },
        Kind::EnumDeclaration(p0, p1) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(many(8, Some(p1))),
            _ => None,
        },
        Kind::EnumMember(p0, p1) => match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(7, handle(*p1))),
            _ => None,
        },
        Kind::TypeReference(p0, p1) => match slot {
            0 => Some(one(17, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            _ => None,
        },
        Kind::TypeQuery(p0, p1) => match slot {
            0 => Some(one(74, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_3(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::TypeOperator(p0, p1) => match slot {
            0 => Some(Field { role: Role(88), value: Value::Token(Some(match p0 {
                TypeOperator::Keyof => TokenKind::KwKeyof,
                TypeOperator::Unique => TokenKind::KwUnique,
                TypeOperator::Readonly => TokenKind::KwReadonly,
            })) }),
            1 => Some(one(6, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_4(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::NoSubstitutionTemplateLiteral => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        },
        Kind::TemplateHead => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        },
        Kind::TemplateMiddle => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        },
        Kind::TemplateTail => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        },
        Kind::TemplateExpression(p0, p1) => match slot {
            0 => Some(one(64, Some(Handle::Arena(*p0)))),
            1 => Some(many(65, Some(p1))),
            _ => None,
        },
        Kind::TemplateSpan(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(66, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::TemplateLiteralType(p0, p1) => match slot {
            0 => Some(one(64, Some(Handle::Arena(*p0)))),
            1 => Some(many(65, Some(p1))),
            _ => None,
        },
        Kind::TemplateLiteralTypeSpan(p0, p1) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(one(66, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_5(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::LiteralType(p0) => match slot {
            0 => Some(one(66, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ArrayType(p0) => match slot {
            0 => Some(one(85, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::IndexedAccessType(p0, p1) => match slot {
            0 => Some(one(86, Some(Handle::Arena(*p0)))),
            1 => Some(one(87, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::JsDocNullableType(p0, p1) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(Field { role: Role(89), value: Value::Flag(*p1) }),
            _ => None,
        },
        Kind::OptionalType(p0) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::RestType(p0) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::NamedTupleMember { dots: p0, name: p1, question: p2, ty: p3 } => match slot {
            0 => Some(one(3, handle(*p0))),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            2 => Some(one(5, handle(*p2))),
            3 => Some(one(6, Some(Handle::Arena(*p3)))),
            _ => None,
        },
        Kind::JsDocNonNullableType(p0, p1) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(Field { role: Role(89), value: Value::Flag(*p1) }),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_6(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::InferType(p0) => match slot {
            0 => Some(one(82, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::TypeAssertionExpression(p0, p1) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(one(10, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::PrefixUnaryExpression { operator: p0, operand: p1 } => match slot {
            0 => Some(Field { role: Role(88), value: Value::Token(Some(*p0)) }),
            1 => Some(one(107, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::PostfixUnaryExpression { operator: p0, operand: p1 } => match slot {
            0 => Some(Field { role: Role(88), value: Value::Token(Some(*p0)) }),
            1 => Some(one(107, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::AwaitExpression(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::DeleteExpression(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::TypeOfExpression(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::VoidExpression(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_7(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::NumericLiteral => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(59), value: Value::Derived }),
            _ => None,
        },
        Kind::BigIntLiteral => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            _ => None,
        },
        Kind::StringLiteral { extended_unicode_escape: p0 } => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(60), value: Value::Derived }),
            2 => Some(Field { role: Role(61), value: Value::Flag(*p0) }),
            _ => None,
        },
        Kind::RegularExpressionLiteral => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            _ => None,
        },
        Kind::ReturnStatement(p0) => match slot {
            0 => Some(one(10, handle(*p0))),
            _ => None,
        },
        Kind::ThrowStatement(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ExpressionStatement(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_8(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::IfStatement(p0, p1, p2) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(32, Some(Handle::Arena(*p1)))),
            2 => Some(one(33, handle(*p2))),
            _ => None,
        },
        Kind::WithStatement(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(28, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::LabeledStatement(p0, p1) => match slot {
            0 => Some(one(34, Some(Handle::Arena(*p0)))),
            1 => Some(one(28, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::WhileStatement(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(28, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::DoStatement(p0, p1) => match slot {
            0 => Some(one(28, Some(Handle::Arena(*p0)))),
            1 => Some(one(10, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::ForStatement(p0, p1, p2, p3) => match slot {
            0 => Some(one(7, handle(*p0))),
            1 => Some(one(35, handle(*p1))),
            2 => Some(one(36, handle(*p2))),
            3 => Some(one(28, Some(Handle::Arena(*p3)))),
            _ => None,
        },
        Kind::ForInStatement(p0, p1, p2) => match slot {
            0 => Some(one(7, Some(Handle::Arena(*p0)))),
            1 => Some(one(10, Some(Handle::Arena(*p1)))),
            2 => Some(one(28, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_9(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::SwitchStatement(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(37, Some(Handle::Arena(*p1)))),
            2 => Some(Field { role: Role(38), value: Value::Flag(false) }),
            _ => None,
        },
        Kind::CaseBlock(p0) => match slot {
            0 => Some(many(39, Some(p0))),
            _ => None,
        },
        Kind::CaseClause(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(many(0, Some(p1))),
            _ => None,
        },
        Kind::DefaultClause(p0) => match slot {
            0 => Some(many(0, Some(p0))),
            _ => None,
        },
        Kind::TryStatement(p0, p1, p2) => match slot {
            0 => Some(one(40, Some(Handle::Arena(*p0)))),
            1 => Some(one(41, handle(*p1))),
            2 => Some(one(42, handle(*p2))),
            _ => None,
        },
        Kind::CatchClause(p0, p1) => match slot {
            0 => Some(one(43, handle(*p0))),
            1 => Some(one(44, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::BreakStatement(p0) => match slot {
            0 => Some(one(34, handle(*p0))),
            _ => None,
        },
        Kind::ContinueStatement(p0) => match slot {
            0 => Some(one(34, handle(*p0))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_10(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::YieldExpression(p0, p1) => match slot {
            0 => Some(one(23, handle(*p0))),
            1 => Some(one(10, handle(*p1))),
            _ => None,
        },
        Kind::BinaryExpression(p0, p1, p2) => match slot {
            0 => Some(one(72, Some(Handle::Arena(*p0)))),
            1 => Some(one(101, Some(Handle::Arena(*p1)))),
            2 => Some(one(73, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::AsExpression(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(6, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::SatisfiesExpression(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(6, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::ConditionalExpression(p0, p1, p2, p3, p4) => match slot {
            0 => Some(one(35, Some(Handle::Arena(*p0)))),
            1 => Some(one(5, Some(Handle::Arena(*p1)))),
            2 => Some(one(102, Some(Handle::Arena(*p2)))),
            3 => Some(one(103, Some(Handle::Arena(*p3)))),
            4 => Some(one(104, Some(Handle::Arena(*p4)))),
            5 => Some(Field { role: Role(105), value: Value::Derived }),
            6 => Some(Field { role: Role(106), value: Value::Derived }),
            _ => None,
        },
        Kind::ConditionalType(p0, p1, p2, p3) => match slot {
            0 => Some(one(78, Some(Handle::Arena(*p0)))),
            1 => Some(one(79, Some(Handle::Arena(*p1)))),
            2 => Some(one(80, Some(Handle::Arena(*p2)))),
            3 => Some(one(81, Some(Handle::Arena(*p3)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_11(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::IndexSignature(p0, p1) => match slot {
            0 => Some(many(2, None)),
            1 => Some(many(20, Some(p0))),
            2 => Some(one(6, handle(*p1))),
            3 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::CallSignature(p0, p1, p2) => match slot {
            0 => Some(optional_many(19, p0)),
            1 => Some(many(20, Some(p1))),
            2 => Some(one(6, handle(*p2))),
            3 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::ConstructSignature(p0, p1, p2) => match slot {
            0 => Some(optional_many(19, p0)),
            1 => Some(many(20, Some(p1))),
            2 => Some(one(6, handle(*p2))),
            3 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::GetAccessor(p0, p1, p2, p3, p4) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(many(20, Some(p2))),
            4 => Some(one(6, handle(*p3))),
            5 => Some(one(21, handle(*p4))),
            6 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::SetAccessor(p0, p1, p2, p3, p4) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(many(20, Some(p2))),
            4 => Some(one(6, handle(*p3))),
            5 => Some(one(21, handle(*p4))),
            6 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::TypeAliasDeclaration(p0, p1, p2) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(one(6, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_12(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::FunctionType { type_parameters: p0, parameters: p1, result: p2 } => match slot {
            0 => Some(optional_many(19, p0)),
            1 => Some(many(20, Some(p1))),
            2 => Some(one(6, Some(Handle::Arena(*p2)))),
            3 => Some(Field { role: Role(2), value: Value::Derived }),
            4 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::SpreadElement(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::SpreadAssignment(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_13(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::Block(p0, p1) => match slot {
            0 => Some(many(0, Some(p0))),
            1 => Some(Field { role: Role(29), value: Value::Flag(*p1) }),
            _ => None,
        },
        Kind::ArrayLiteralExpression(p0, p1) => match slot {
            0 => Some(many(47, Some(p0))),
            1 => Some(Field { role: Role(29), value: Value::Flag(*p1) }),
            _ => None,
        },
        Kind::ObjectLiteralExpression(p0, p1) => match slot {
            0 => Some(many(96, Some(p0))),
            1 => Some(Field { role: Role(29), value: Value::Flag(*p1) }),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_14(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::TupleType(p0) => match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        },
        Kind::IntersectionType(p0) => match slot {
            0 => Some(many(69, Some(p0))),
            _ => None,
        },
        Kind::UnionType(p0) => match slot {
            0 => Some(many(69, Some(p0))),
            _ => None,
        },
        Kind::TypeLiteral(p0) => match slot {
            0 => Some(many(8, Some(p0))),
            _ => None,
        },
        Kind::MethodSignature(p0, p1, p2, p3, p4) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(one(5, handle(*p1))),
            3 => Some(optional_many(19, p2)),
            4 => Some(many(20, Some(p3))),
            5 => Some(one(6, handle(*p4))),
            6 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        },
        Kind::PropertySignature(p0, p1, p2, p3) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(one(5, handle(*p1))),
            3 => Some(one(6, handle(*p2))),
            4 => Some(one(7, handle(*p3))),
            _ => None,
        },
        Kind::ArrayBindingPattern(p0) => match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        },
        Kind::ObjectBindingPattern(p0) => match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_15(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::ComputedPropertyName(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ParenthesizedExpression(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ParenthesizedType(p0) => match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::VariableStatement(p0) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(30, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::VariableDeclarationList(_, p1, _) => match slot {
            0 => Some(many(31, Some(p1))),
            _ => None,
        },
        Kind::VariableDeclaration { name: p0, bang: p1, ty: p2, init: p3 } => match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(24, handle(*p1))),
            2 => Some(one(6, handle(*p2))),
            3 => Some(one(7, handle(*p3))),
            _ => None,
        },
        Kind::BindingElement { dot_dot_dot_token: p0, property_name: p1, name: p2, initializer: p3 } => match slot {
            0 => Some(one(3, handle(*p0))),
            1 => Some(one(46, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            3 => Some(one(7, handle(*p3))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_17(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::JsDocNamepathType => match slot {
            0 => Some(Field { role: Role(6), value: Value::Derived }),
            _ => None,
        },
        Kind::MetaProperty { keyword: p0, name: p1 } => match slot {
            0 => Some(Field { role: Role(57), value: Value::Token(Some(*p0)) }),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::QualifiedName { left: p0, right: p1 } => match slot {
            0 => Some(one(72, Some(Handle::Arena(*p0)))),
            1 => Some(one(73, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::JsxOpeningElement(p0, p1, p2) => match slot {
            0 => Some(one(95, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            2 => Some(one(53, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::JsxSelfClosingElement(p0, p1, p2) => match slot {
            0 => Some(one(95, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            2 => Some(one(53, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_18(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::JsxElement(p0, p1, p2) => match slot {
            0 => Some(one(92, Some(Handle::Arena(*p0)))),
            1 => Some(many(93, Some(p1))),
            2 => Some(one(94, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::JsxFragment(p0, p1, p2) => match slot {
            0 => Some(one(99, Some(Handle::Arena(*p0)))),
            1 => Some(many(93, Some(p1))),
            2 => Some(one(100, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::JsxExpression(p0, p1) => match slot {
            0 => Some(one(3, handle(*p0))),
            1 => Some(one(10, handle(*p1))),
            _ => None,
        },
        Kind::JsxAttributes(p0) => match slot {
            0 => Some(many(96, Some(p0))),
            _ => None,
        },
        Kind::JsxAttribute(p0, p1) => match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(7, handle(*p1))),
            _ => None,
        },
        Kind::JsxSpreadAttribute(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::JsxText(p0) => match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(97), value: Value::Flag(*p0) }),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_19(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::JsxNamespacedName { namespace: p0, name: p1 } => match slot {
            0 => Some(one(98, Some(Handle::Arena(*p0)))),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::PropertyAccessExpression { expression: p0, name: p1 } => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(11, None)),
            2 => Some(one(4, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::ElementAccessExpression(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(11, None)),
            2 => Some(one(16, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::NonNullExpression(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ClassDeclaration(p0, p1, p2, p3) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, handle(*p0))),
            2 => Some(optional_many(19, p1)),
            3 => Some(optional_many(67, p2)),
            4 => Some(many(8, Some(p3))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_20(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::ClassExpression(p0, p1, p2, p3, p4) => match slot {
            0 => Some(optional_many(2, p0)),
            1 => Some(one(4, handle(*p1))),
            2 => Some(optional_many(19, p2)),
            3 => Some(optional_many(67, p3)),
            4 => Some(many(8, Some(p4))),
            _ => None,
        },
        Kind::InterfaceDeclaration(p0, p1, p2, p3) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(optional_many(67, p2)),
            4 => Some(many(8, Some(p3))),
            _ => None,
        },
        Kind::HeritageClause(p0, p1) => match slot {
            0 => Some(Field { role: Role(68), value: Value::Token(Some(if *p0 { TokenKind::KwExtends } else { TokenKind::KwImplements })) }),
            1 => Some(many(69, Some(p1))),
            _ => None,
        },
        Kind::HeritageBase(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(many(12, None)),
            _ => None,
        },
        Kind::ExpressionWithTypeArguments(p0, p1) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(many(12, Some(p1))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_21(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::JsxClosingElement(p0) => match slot {
            0 => Some(one(95, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ImportSpecifier { is_type_only: p0, property_name: p1, name: p2 } => match slot {
            0 => Some(Field { role: Role(45), value: Value::Flag(*p0) }),
            1 => Some(one(46, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::ExportSpecifier { is_type_only: p0, property_name: p1, name: p2 } => match slot {
            0 => Some(Field { role: Role(45), value: Value::Flag(*p0) }),
            1 => Some(one(46, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::NamedImports(p0) => match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        },
        Kind::NamedExports(p0) => match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        },
        Kind::ImportClause { phase: p0, name: p1, named_bindings: p2 } => match slot {
            0 => Some(Field { role: Role(45), value: Value::Flag(matches!(p0, ImportPhase::TypeOnly)) }),
            1 => Some(Field { role: Role(48), value: Value::Token(match p0 {
                ImportPhase::Ordinary => None,
                ImportPhase::TypeOnly => Some(TokenKind::KwType),
                ImportPhase::Deferred => Some(TokenKind::KwDefer),
            }) }),
            2 => Some(one(4, handle(*p1))),
            3 => Some(one(49, handle(*p2))),
            _ => None,
        },
        Kind::NamespaceImport(p0) => match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::NamespaceExport(p0) => match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_22(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::ExportAssignment(p0, p1) => match slot {
            0 => Some(many(2, None)),
            1 => Some(Field { role: Role(56), value: Value::Flag(*p0) }),
            2 => Some(one(10, Some(Handle::Arena(*p1)))),
            _ => None,
        },
        Kind::ExternalModuleReference(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::ImportEqualsDeclaration(p0, p1, p2) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(Field { role: Role(45), value: Value::Flag(*p1) }),
            3 => Some(one(54, Some(Handle::Arena(*p2)))),
            _ => None,
        },
        Kind::ImportDeclaration(p0, p1, p2) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(50, handle(*p0))),
            2 => Some(one(51, Some(Handle::Arena(*p1)))),
            3 => Some(Field { role: Role(52), value: Value::Derived }),
            4 => Some(one(53, handle(*p2))),
            _ => None,
        },
        Kind::ExportDeclaration(p0, p1, p2, p3) => match slot {
            0 => Some(many(2, None)),
            1 => Some(Field { role: Role(45), value: Value::Flag(*p0) }),
            2 => Some(one(55, handle(*p1))),
            3 => Some(one(51, handle(*p2))),
            4 => Some(Field { role: Role(52), value: Value::Derived }),
            5 => Some(one(53, handle(*p3))),
            _ => None,
        },
        Kind::NamespaceExportDeclaration(p0) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        Kind::SingleParameter(p0) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(3, None)),
            2 => Some(one(4, Some(Handle::Arena(*p0)))),
            3 => Some(one(5, None)),
            4 => Some(one(6, None)),
            5 => Some(one(7, None)),
            _ => None,
        },
        Kind::Decorator(p0) => match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_23(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::Parameter { modifiers: p0, dots: p1, name: p2, question: p3, ty: p4, init: p5 } => match slot {
            0 => Some(optional_many(2, p0)),
            1 => Some(one(3, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            3 => Some(one(5, handle(*p3))),
            4 => Some(one(6, handle(*p4))),
            5 => Some(one(7, handle(*p5))),
            _ => None,
        },
        Kind::ClassStaticBlockDeclaration(p0) => match slot {
            0 => Some(many(2, None)),
            1 => Some(one(21, Some(Handle::Arena(*p0)))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
fn direct_24(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::TypeParameter { modifiers: p0, name: p1, constraint: p2, default_type: p3, expression: p4 } => match slot {
            0 => Some(optional_many(2, p0)),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            2 => Some(one(83, handle(*p2))),
            3 => Some(one(84, handle(*p3))),
            4 => Some(one(10, handle(*p4))),
            _ => None,
        },
        _ => None,
    }
}

#[rustfmt::skip]
pub(super) fn direct(n: &Node, slot: usize) -> Option<Field<'_>> {
    match &n.kind {
        Kind::Identifier | Kind::PrivateIdentifier | Kind::ImportAttribute(..)
        | Kind::ImportAttributes(..) => direct_0(n, slot),
        Kind::ImportType { .. } | Kind::MappedType { .. } | Kind::TypePredicate { .. }
        | Kind::JsDocFunctionType(..) | Kind::JsDocParameter(..) => direct_1(n, slot),
        Kind::JsDocVariadicType(..) | Kind::JsDocOptionalType(..) | Kind::ModuleDeclaration { .. }
        | Kind::ModuleBlock(..) | Kind::EnumDeclaration(..) | Kind::EnumMember(..)
        | Kind::TypeReference(..) | Kind::TypeQuery(..) => direct_2(n, slot),
        Kind::TypeOperator(..) => direct_3(n, slot),
        Kind::NoSubstitutionTemplateLiteral | Kind::TemplateHead | Kind::TemplateMiddle
        | Kind::TemplateTail | Kind::TemplateExpression(..) | Kind::TemplateSpan(..)
        | Kind::TemplateLiteralType(..) | Kind::TemplateLiteralTypeSpan(..) => direct_4(n, slot),
        Kind::LiteralType(..) | Kind::ArrayType(..) | Kind::IndexedAccessType(..)
        | Kind::JsDocNullableType(..) | Kind::OptionalType(..) | Kind::RestType(..)
        | Kind::NamedTupleMember { .. } | Kind::JsDocNonNullableType(..) => direct_5(n, slot),
        Kind::InferType(..) | Kind::TypeAssertionExpression(..) | Kind::PrefixUnaryExpression { .. }
        | Kind::PostfixUnaryExpression { .. } | Kind::AwaitExpression(..) | Kind::DeleteExpression(..)
        | Kind::TypeOfExpression(..) | Kind::VoidExpression(..) => direct_6(n, slot),
        Kind::NumericLiteral | Kind::BigIntLiteral | Kind::StringLiteral { .. }
        | Kind::RegularExpressionLiteral | Kind::ReturnStatement(..) | Kind::ThrowStatement(..)
        | Kind::ExpressionStatement(..) => direct_7(n, slot),
        Kind::IfStatement(..) | Kind::WithStatement(..) | Kind::LabeledStatement(..)
        | Kind::WhileStatement(..) | Kind::DoStatement(..) | Kind::ForStatement(..)
        | Kind::ForInStatement(..) => direct_8(n, slot),
        Kind::SwitchStatement(..) | Kind::CaseBlock(..) | Kind::CaseClause(..) | Kind::DefaultClause(..)
        | Kind::TryStatement(..) | Kind::CatchClause(..) | Kind::BreakStatement(..)
        | Kind::ContinueStatement(..) => direct_9(n, slot),
        Kind::YieldExpression(..) | Kind::BinaryExpression(..) | Kind::AsExpression(..)
        | Kind::SatisfiesExpression(..) | Kind::ConditionalExpression(..) | Kind::ConditionalType(..) => direct_10(n, slot),
        Kind::IndexSignature(..) | Kind::CallSignature(..) | Kind::ConstructSignature(..)
        | Kind::GetAccessor(..) | Kind::SetAccessor(..) | Kind::TypeAliasDeclaration(..) => direct_11(n, slot),
        Kind::FunctionType { .. } | Kind::SpreadElement(..) | Kind::SpreadAssignment(..) => direct_12(n, slot),
        Kind::Block(..) | Kind::ArrayLiteralExpression(..) | Kind::ObjectLiteralExpression(..) => direct_13(n, slot),
        Kind::TupleType(..) | Kind::IntersectionType(..) | Kind::UnionType(..) | Kind::TypeLiteral(..)
        | Kind::MethodSignature(..) | Kind::PropertySignature(..) | Kind::ArrayBindingPattern(..)
        | Kind::ObjectBindingPattern(..) => direct_14(n, slot),
        Kind::ComputedPropertyName(..) | Kind::ParenthesizedExpression(..) | Kind::ParenthesizedType(..)
        | Kind::VariableStatement(..) | Kind::VariableDeclarationList(..)
        | Kind::VariableDeclaration { .. } | Kind::BindingElement { .. } => direct_15(n, slot),
        Kind::JsDocNamepathType | Kind::MetaProperty { .. } | Kind::QualifiedName { .. }
        | Kind::JsxOpeningElement(..) | Kind::JsxSelfClosingElement(..) => direct_17(n, slot),
        Kind::JsxElement(..) | Kind::JsxFragment(..) | Kind::JsxExpression(..) | Kind::JsxAttributes(..)
        | Kind::JsxAttribute(..) | Kind::JsxSpreadAttribute(..) | Kind::JsxText(..) => direct_18(n, slot),
        Kind::JsxNamespacedName { .. } | Kind::PropertyAccessExpression { .. }
        | Kind::ElementAccessExpression(..) | Kind::NonNullExpression(..) | Kind::ClassDeclaration(..) => direct_19(n, slot),
        Kind::ClassExpression(..) | Kind::InterfaceDeclaration(..) | Kind::HeritageClause(..)
        | Kind::HeritageBase(..) | Kind::ExpressionWithTypeArguments(..) => direct_20(n, slot),
        Kind::JsxClosingElement(..) | Kind::ImportSpecifier { .. } | Kind::ExportSpecifier { .. }
        | Kind::NamedImports(..) | Kind::NamedExports(..) | Kind::ImportClause { .. }
        | Kind::NamespaceImport(..) | Kind::NamespaceExport(..) => direct_21(n, slot),
        Kind::ExportAssignment(..) | Kind::ExternalModuleReference(..)
        | Kind::ImportEqualsDeclaration(..) | Kind::ImportDeclaration(..) | Kind::ExportDeclaration(..)
        | Kind::NamespaceExportDeclaration(..) | Kind::SingleParameter(..) | Kind::Decorator(..) => direct_22(n, slot),
        Kind::Parameter { .. } | Kind::ClassStaticBlockDeclaration(..) => direct_23(n, slot),
        Kind::TypeParameter { .. } => direct_24(n, slot),
        Kind::ThisKeyword | Kind::IntrinsicKeyword | Kind::ThisType | Kind::AssertsKeyword
        | Kind::TypeOfImport(..) | Kind::MissingTypeReference | Kind::JsDocFunctionReference
        | Kind::AsyncKeyword | Kind::KeywordType(..) | Kind::Modifier(..) | Kind::SuperKeyword
        | Kind::NullKeyword | Kind::TrueKeyword | Kind::FalseKeyword | Kind::EmptyStatement
        | Kind::ForOfStatement(..) | Kind::DebuggerStatement | Kind::SimpleArrow { .. }
        | Kind::ParenArrow { .. } | Kind::EqualsGreaterThanToken | Kind::FunctionDeclaration(..)
        | Kind::FunctionExpression(..) | Kind::ConstructorType { .. } | Kind::SemicolonClassElement
        | Kind::OmittedExpression | Kind::PropertyAssignment(..) | Kind::ShorthandPropertyAssignment(..)
        | Kind::ValueGetter(..) | Kind::ValueSetter(..) | Kind::MethodDeclaration(..)
        | Kind::LoopDeclarations(..) | Kind::DotDotDotToken | Kind::ExclamationToken
        | Kind::QuestionToken | Kind::ColonToken | Kind::ReadonlyKeyword | Kind::PlusToken
        | Kind::MinusToken | Kind::JsDocAllType | Kind::JsDocUnknownType | Kind::Operator(..)
        | Kind::ImportKeyword | Kind::JsxOpeningFragment | Kind::JsxClosingFragment
        | Kind::QuestionDotToken | Kind::Optional(..) | Kind::CallExpression(..)
        | Kind::TaggedTemplateExpression(..) | Kind::NewExpression(..) | Kind::ThisParameter { .. }
        | Kind::ModifiedClassMember(..) | Kind::Constructor(..) | Kind::PropertyDeclaration { .. }
        | Kind::ModifiedDeclaration(..) | Kind::ModifiedTypeMember(..) | Kind::ModifiedParameter { .. } => None,
    }
}
