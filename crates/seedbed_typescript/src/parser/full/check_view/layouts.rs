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
fn select_keyword_type(key: TokenKind) -> Option<Tag> {
    if matches!(key, TokenKind::KwAny) { return Some(Tag::AnyKeyword); }
    if matches!(key, TokenKind::KwUnknown) { return Some(Tag::UnknownKeyword); }
    if matches!(key, TokenKind::KwString) { return Some(Tag::StringKeyword); }
    if matches!(key, TokenKind::KwNumber) { return Some(Tag::NumberKeyword); }
    if matches!(key, TokenKind::KwBigint) { return Some(Tag::BigIntKeyword); }
    if matches!(key, TokenKind::KwSymbol) { return Some(Tag::SymbolKeyword); }
    if matches!(key, TokenKind::KwBoolean) { return Some(Tag::BooleanKeyword); }
    if matches!(key, TokenKind::KwUndefined) { return Some(Tag::UndefinedKeyword); }
    if matches!(key, TokenKind::KwNever) { return Some(Tag::NeverKeyword); }
    if matches!(key, TokenKind::KwObject) { return Some(Tag::ObjectKeyword); }
    if matches!(key, TokenKind::KwVoid) { return Some(Tag::VoidKeyword); }
    None
}

#[rustfmt::skip]
fn select_modifier(key: TokenKind) -> Option<Tag> {
    if matches!(key, TokenKind::KwAbstract) { return Some(Tag::AbstractKeyword); }
    if matches!(key, TokenKind::KwAccessor) { return Some(Tag::AccessorKeyword); }
    if matches!(key, TokenKind::KwAsync) { return Some(Tag::AsyncKeyword); }
    if matches!(key, TokenKind::KwConst) { return Some(Tag::ConstKeyword); }
    if matches!(key, TokenKind::KwDeclare) { return Some(Tag::DeclareKeyword); }
    if matches!(key, TokenKind::KwDefault) { return Some(Tag::DefaultKeyword); }
    if matches!(key, TokenKind::KwExport) { return Some(Tag::ExportKeyword); }
    if matches!(key, TokenKind::KwIn) { return Some(Tag::InKeyword); }
    if matches!(key, TokenKind::KwOut) { return Some(Tag::OutKeyword); }
    if matches!(key, TokenKind::KwOverride) { return Some(Tag::OverrideKeyword); }
    if matches!(key, TokenKind::KwPrivate) { return Some(Tag::PrivateKeyword); }
    if matches!(key, TokenKind::KwProtected) { return Some(Tag::ProtectedKeyword); }
    if matches!(key, TokenKind::KwPublic) { return Some(Tag::PublicKeyword); }
    if matches!(key, TokenKind::KwReadonly) { return Some(Tag::ReadonlyKeyword); }
    if matches!(key, TokenKind::KwStatic) { return Some(Tag::StaticKeyword); }
    None
}

#[rustfmt::skip]
fn select_operator(key: TokenKind) -> Option<Tag> {
    if matches!(key, TokenKind::Power) { return Some(Tag::AsteriskAsteriskToken); }
    if matches!(key, TokenKind::Star) { return Some(Tag::AsteriskToken); }
    if matches!(key, TokenKind::Slash) { return Some(Tag::SlashToken); }
    if matches!(key, TokenKind::Percent) { return Some(Tag::PercentToken); }
    if matches!(key, TokenKind::Plus) { return Some(Tag::PlusToken); }
    if matches!(key, TokenKind::Minus) { return Some(Tag::MinusToken); }
    if matches!(key, TokenKind::LeftShift) { return Some(Tag::LessThanLessThanToken); }
    if matches!(key, TokenKind::RightShift) { return Some(Tag::GreaterThanGreaterThanToken); }
    if matches!(key, TokenKind::UnsignedRightShift) { return Some(Tag::GreaterThanGreaterThanGreaterThanToken); }
    if matches!(key, TokenKind::Less) { return Some(Tag::LessThanToken); }
    if matches!(key, TokenKind::Greater) { return Some(Tag::GreaterThanToken); }
    if matches!(key, TokenKind::LessEqual) { return Some(Tag::LessThanEqualsToken); }
    if matches!(key, TokenKind::GreaterEqual) { return Some(Tag::GreaterThanEqualsToken); }
    if matches!(key, TokenKind::KwInstanceof) { return Some(Tag::InstanceOfKeyword); }
    if matches!(key, TokenKind::KwIn) { return Some(Tag::InKeyword); }
    if matches!(key, TokenKind::EqualEqual) { return Some(Tag::EqualsEqualsToken); }
    if matches!(key, TokenKind::NotEqual) { return Some(Tag::ExclamationEqualsToken); }
    if matches!(key, TokenKind::StrictEqual) { return Some(Tag::EqualsEqualsEqualsToken); }
    if matches!(key, TokenKind::StrictNotEqual) { return Some(Tag::ExclamationEqualsEqualsToken); }
    if matches!(key, TokenKind::Ampersand) { return Some(Tag::AmpersandToken); }
    if matches!(key, TokenKind::Caret) { return Some(Tag::CaretToken); }
    if matches!(key, TokenKind::Bar) { return Some(Tag::BarToken); }
    if matches!(key, TokenKind::LogicalAnd) { return Some(Tag::AmpersandAmpersandToken); }
    if matches!(key, TokenKind::LogicalOr) { return Some(Tag::BarBarToken); }
    if matches!(key, TokenKind::Nullish) { return Some(Tag::QuestionQuestionToken); }
    if matches!(key, TokenKind::Comma) { return Some(Tag::CommaToken); }
    if matches!(key, TokenKind::Equal) { return Some(Tag::EqualsToken); }
    if matches!(key, TokenKind::PlusAssign) { return Some(Tag::PlusEqualsToken); }
    if matches!(key, TokenKind::MinusAssign) { return Some(Tag::MinusEqualsToken); }
    if matches!(key, TokenKind::StarAssign) { return Some(Tag::AsteriskEqualsToken); }
    if matches!(key, TokenKind::PowerAssign) { return Some(Tag::AsteriskAsteriskEqualsToken); }
    if matches!(key, TokenKind::SlashAssign) { return Some(Tag::SlashEqualsToken); }
    if matches!(key, TokenKind::PercentAssign) { return Some(Tag::PercentEqualsToken); }
    if matches!(key, TokenKind::LeftShiftAssign) { return Some(Tag::LessThanLessThanEqualsToken); }
    if matches!(key, TokenKind::RightShiftAssign) { return Some(Tag::GreaterThanGreaterThanEqualsToken); }
    if matches!(key, TokenKind::UnsignedRightShiftAssign) { return Some(Tag::GreaterThanGreaterThanGreaterThanEqualsToken); }
    if matches!(key, TokenKind::AmpersandAssign) { return Some(Tag::AmpersandEqualsToken); }
    if matches!(key, TokenKind::BarAssign) { return Some(Tag::BarEqualsToken); }
    if matches!(key, TokenKind::CaretAssign) { return Some(Tag::CaretEqualsToken); }
    if matches!(key, TokenKind::LogicalAndAssign) { return Some(Tag::AmpersandAmpersandEqualsToken); }
    if matches!(key, TokenKind::LogicalOrAssign) { return Some(Tag::BarBarEqualsToken); }
    if matches!(key, TokenKind::NullishAssign) { return Some(Tag::QuestionQuestionEqualsToken); }
    None
}

#[rustfmt::skip]
fn ordinary_0(n: &Node) -> Option<Header> {
    if let Kind::Identifier = &n.kind {
        return Some(Header { tag: Tag::Identifier, span: n.span, flags: context(n.context) });
    }
    if let Kind::PrivateIdentifier = &n.kind {
        return Some(Header { tag: Tag::PrivateIdentifier, span: n.span, flags: context(n.context) });
    }
    if let Kind::ThisKeyword = &n.kind {
        return Some(Header { tag: Tag::ThisKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::IntrinsicKeyword = &n.kind {
        return Some(Header { tag: Tag::IntrinsicKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::ThisType = &n.kind {
        return Some(Header { tag: Tag::ThisType, span: n.span, flags: context(n.context) });
    }
    if let Kind::AssertsKeyword = &n.kind {
        return Some(Header { tag: Tag::AssertsKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportAttribute(..) = &n.kind {
        return Some(Header { tag: Tag::ImportAttribute, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportAttributes(..) = &n.kind {
        return Some(Header { tag: Tag::ImportAttributes, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_1(n: &Node) -> Option<Header> {
    if let Kind::ImportType { .. } = &n.kind {
        return Some(Header { tag: Tag::ImportType, span: n.span, flags: context(n.context) });
    }
    if let Kind::MappedType { .. } = &n.kind {
        return Some(Header { tag: Tag::MappedType, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypePredicate { .. } = &n.kind {
        return Some(Header { tag: Tag::TypePredicate, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocFunctionType(..) = &n.kind {
        return Some(Header { tag: Tag::JSDocFunctionType, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocParameter(..) = &n.kind {
        return Some(Header { tag: Tag::Parameter, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_2(n: &Node) -> Option<Header> {
    if let Kind::JsDocVariadicType(..) = &n.kind {
        return Some(Header { tag: Tag::JSDocVariadicType, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocOptionalType(..) = &n.kind {
        return Some(Header { tag: Tag::JSDocOptionalType, span: n.span, flags: context(n.context) });
    }
    if let Kind::ModuleDeclaration { name: _, body: _, namespace_keyword: p2, nested_namespace: p3, global_augmentation: p4 } = &n.kind {
        return Some(Header { tag: Tag::ModuleDeclaration, span: n.span, flags: Flags { namespace_keyword: *p2, nested: *p3, global: *p4, ..context(n.context) } });
    }
    if let Kind::ModuleBlock(..) = &n.kind {
        return Some(Header { tag: Tag::ModuleBlock, span: n.span, flags: context(n.context) });
    }
    if let Kind::EnumDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::EnumDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::EnumMember(..) = &n.kind {
        return Some(Header { tag: Tag::EnumMember, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeReference(..) = &n.kind {
        return Some(Header { tag: Tag::TypeReference, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeQuery(..) = &n.kind {
        return Some(Header { tag: Tag::TypeQuery, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn ordinary_3(n: &Node) -> Option<Header> {
    if let Kind::AsyncKeyword = &n.kind {
        return Some(Header { tag: Tag::AsyncKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::KeywordType(p0) = &n.kind {
        let Some(tag) = select_keyword_type(*p0) else { return None };
        return Some(Header { tag, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeOperator(..) = &n.kind {
        return Some(Header { tag: Tag::TypeOperator, span: n.span, flags: context(n.context) });
    }
    if let Kind::Modifier(p0) = &n.kind {
        let Some(tag) = select_modifier(*p0) else { return None };
        return Some(Header { tag, span: n.span, flags: context(n.context) });
    }
    if let Kind::SuperKeyword = &n.kind {
        return Some(Header { tag: Tag::SuperKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::NullKeyword = &n.kind {
        return Some(Header { tag: Tag::NullKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::TrueKeyword = &n.kind {
        return Some(Header { tag: Tag::TrueKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::FalseKeyword = &n.kind {
        return Some(Header { tag: Tag::FalseKeyword, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_4(n: &Node) -> Option<Header> {
    if let Kind::NoSubstitutionTemplateLiteral = &n.kind {
        return Some(Header { tag: Tag::NoSubstitutionTemplateLiteral, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateHead = &n.kind {
        return Some(Header { tag: Tag::TemplateHead, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateMiddle = &n.kind {
        return Some(Header { tag: Tag::TemplateMiddle, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateTail = &n.kind {
        return Some(Header { tag: Tag::TemplateTail, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateExpression(..) = &n.kind {
        return Some(Header { tag: Tag::TemplateExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateSpan(..) = &n.kind {
        return Some(Header { tag: Tag::TemplateSpan, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateLiteralType(..) = &n.kind {
        return Some(Header { tag: Tag::TemplateLiteralType, span: n.span, flags: context(n.context) });
    }
    if let Kind::TemplateLiteralTypeSpan(..) = &n.kind {
        return Some(Header { tag: Tag::TemplateLiteralTypeSpan, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_5(n: &Node) -> Option<Header> {
    if let Kind::LiteralType(..) = &n.kind {
        return Some(Header { tag: Tag::LiteralType, span: n.span, flags: context(n.context) });
    }
    if let Kind::ArrayType(..) = &n.kind {
        return Some(Header { tag: Tag::ArrayType, span: n.span, flags: context(n.context) });
    }
    if let Kind::IndexedAccessType(..) = &n.kind {
        return Some(Header { tag: Tag::IndexedAccessType, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocNullableType(..) = &n.kind {
        return Some(Header { tag: Tag::JSDocNullableType, span: n.span, flags: context(n.context) });
    }
    if let Kind::OptionalType(..) = &n.kind {
        return Some(Header { tag: Tag::OptionalType, span: n.span, flags: context(n.context) });
    }
    if let Kind::RestType(..) = &n.kind {
        return Some(Header { tag: Tag::RestType, span: n.span, flags: context(n.context) });
    }
    if let Kind::NamedTupleMember { .. } = &n.kind {
        return Some(Header { tag: Tag::NamedTupleMember, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocNonNullableType(..) = &n.kind {
        return Some(Header { tag: Tag::JSDocNonNullableType, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_6(n: &Node) -> Option<Header> {
    if let Kind::InferType(..) = &n.kind {
        return Some(Header { tag: Tag::InferType, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeAssertionExpression(..) = &n.kind {
        return Some(Header { tag: Tag::TypeAssertionExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::PrefixUnaryExpression { .. } = &n.kind {
        return Some(Header { tag: Tag::PrefixUnaryExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::PostfixUnaryExpression { .. } = &n.kind {
        return Some(Header { tag: Tag::PostfixUnaryExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::AwaitExpression(..) = &n.kind {
        return Some(Header { tag: Tag::AwaitExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::DeleteExpression(..) = &n.kind {
        return Some(Header { tag: Tag::DeleteExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeOfExpression(..) = &n.kind {
        return Some(Header { tag: Tag::TypeOfExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::VoidExpression(..) = &n.kind {
        return Some(Header { tag: Tag::VoidExpression, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_7(n: &Node) -> Option<Header> {
    if let Kind::NumericLiteral = &n.kind {
        return Some(Header { tag: Tag::NumericLiteral, span: n.span, flags: context(n.context) });
    }
    if let Kind::BigIntLiteral = &n.kind {
        return Some(Header { tag: Tag::BigIntLiteral, span: n.span, flags: context(n.context) });
    }
    if let Kind::StringLiteral { .. } = &n.kind {
        return Some(Header { tag: Tag::StringLiteral, span: n.span, flags: context(n.context) });
    }
    if let Kind::RegularExpressionLiteral = &n.kind {
        return Some(Header { tag: Tag::RegularExpressionLiteral, span: n.span, flags: context(n.context) });
    }
    if let Kind::EmptyStatement = &n.kind {
        return Some(Header { tag: Tag::EmptyStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ReturnStatement(..) = &n.kind {
        return Some(Header { tag: Tag::ReturnStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ThrowStatement(..) = &n.kind {
        return Some(Header { tag: Tag::ThrowStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ExpressionStatement(..) = &n.kind {
        return Some(Header { tag: Tag::ExpressionStatement, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_8(n: &Node) -> Option<Header> {
    if let Kind::IfStatement(..) = &n.kind {
        return Some(Header { tag: Tag::IfStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::WithStatement(..) = &n.kind {
        return Some(Header { tag: Tag::WithStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::LabeledStatement(..) = &n.kind {
        return Some(Header { tag: Tag::LabeledStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::WhileStatement(..) = &n.kind {
        return Some(Header { tag: Tag::WhileStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::DoStatement(..) = &n.kind {
        return Some(Header { tag: Tag::DoStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ForStatement(..) = &n.kind {
        return Some(Header { tag: Tag::ForStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ForInStatement(..) = &n.kind {
        return Some(Header { tag: Tag::ForInStatement, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_9(n: &Node) -> Option<Header> {
    if let Kind::SwitchStatement(..) = &n.kind {
        return Some(Header { tag: Tag::SwitchStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::CaseBlock(..) = &n.kind {
        return Some(Header { tag: Tag::CaseBlock, span: n.span, flags: context(n.context) });
    }
    if let Kind::CaseClause(..) = &n.kind {
        return Some(Header { tag: Tag::CaseClause, span: n.span, flags: context(n.context) });
    }
    if let Kind::DefaultClause(..) = &n.kind {
        return Some(Header { tag: Tag::DefaultClause, span: n.span, flags: context(n.context) });
    }
    if let Kind::TryStatement(..) = &n.kind {
        return Some(Header { tag: Tag::TryStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::CatchClause(..) = &n.kind {
        return Some(Header { tag: Tag::CatchClause, span: n.span, flags: context(n.context) });
    }
    if let Kind::BreakStatement(..) = &n.kind {
        return Some(Header { tag: Tag::BreakStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ContinueStatement(..) = &n.kind {
        return Some(Header { tag: Tag::ContinueStatement, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_10(n: &Node) -> Option<Header> {
    if let Kind::DebuggerStatement = &n.kind {
        return Some(Header { tag: Tag::DebuggerStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::YieldExpression(..) = &n.kind {
        return Some(Header { tag: Tag::YieldExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::BinaryExpression(..) = &n.kind {
        return Some(Header { tag: Tag::BinaryExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::AsExpression(..) = &n.kind {
        return Some(Header { tag: Tag::AsExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::SatisfiesExpression(..) = &n.kind {
        return Some(Header { tag: Tag::SatisfiesExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::ConditionalExpression(..) = &n.kind {
        return Some(Header { tag: Tag::ConditionalExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::ConditionalType(..) = &n.kind {
        return Some(Header { tag: Tag::ConditionalType, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_11(n: &Node) -> Option<Header> {
    if let Kind::EqualsGreaterThanToken = &n.kind {
        return Some(Header { tag: Tag::EqualsGreaterThanToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::IndexSignature(..) = &n.kind {
        return Some(Header { tag: Tag::IndexSignature, span: n.span, flags: context(n.context) });
    }
    if let Kind::CallSignature(..) = &n.kind {
        return Some(Header { tag: Tag::CallSignature, span: n.span, flags: context(n.context) });
    }
    if let Kind::ConstructSignature(..) = &n.kind {
        return Some(Header { tag: Tag::ConstructSignature, span: n.span, flags: context(n.context) });
    }
    if let Kind::GetAccessor(..) = &n.kind {
        return Some(Header { tag: Tag::GetAccessor, span: n.span, flags: context(n.context) });
    }
    if let Kind::SetAccessor(..) = &n.kind {
        return Some(Header { tag: Tag::SetAccessor, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeAliasDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::TypeAliasDeclaration, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_12(n: &Node) -> Option<Header> {
    if let Kind::FunctionType { .. } = &n.kind {
        return Some(Header { tag: Tag::FunctionType, span: n.span, flags: context(n.context) });
    }
    if let Kind::SemicolonClassElement = &n.kind {
        return Some(Header { tag: Tag::SemicolonClassElement, span: n.span, flags: context(n.context) });
    }
    if let Kind::OmittedExpression = &n.kind {
        return Some(Header { tag: Tag::OmittedExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::SpreadElement(..) = &n.kind {
        return Some(Header { tag: Tag::SpreadElement, span: n.span, flags: context(n.context) });
    }
    if let Kind::SpreadAssignment(..) = &n.kind {
        return Some(Header { tag: Tag::SpreadAssignment, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_13(n: &Node) -> Option<Header> {
    if let Kind::Block(..) = &n.kind {
        return Some(Header { tag: Tag::Block, span: n.span, flags: context(n.context) });
    }
    if let Kind::ArrayLiteralExpression(..) = &n.kind {
        return Some(Header { tag: Tag::ArrayLiteralExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::ObjectLiteralExpression(..) = &n.kind {
        return Some(Header { tag: Tag::ObjectLiteralExpression, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_14(n: &Node) -> Option<Header> {
    if let Kind::TupleType(..) = &n.kind {
        return Some(Header { tag: Tag::TupleType, span: n.span, flags: context(n.context) });
    }
    if let Kind::IntersectionType(..) = &n.kind {
        return Some(Header { tag: Tag::IntersectionType, span: n.span, flags: context(n.context) });
    }
    if let Kind::UnionType(..) = &n.kind {
        return Some(Header { tag: Tag::UnionType, span: n.span, flags: context(n.context) });
    }
    if let Kind::TypeLiteral(..) = &n.kind {
        return Some(Header { tag: Tag::TypeLiteral, span: n.span, flags: context(n.context) });
    }
    if let Kind::MethodSignature(..) = &n.kind {
        return Some(Header { tag: Tag::MethodSignature, span: n.span, flags: context(n.context) });
    }
    if let Kind::PropertySignature(..) = &n.kind {
        return Some(Header { tag: Tag::PropertySignature, span: n.span, flags: context(n.context) });
    }
    if let Kind::ArrayBindingPattern(..) = &n.kind {
        return Some(Header { tag: Tag::ArrayBindingPattern, span: n.span, flags: context(n.context) });
    }
    if let Kind::ObjectBindingPattern(..) = &n.kind {
        return Some(Header { tag: Tag::ObjectBindingPattern, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_15(n: &Node) -> Option<Header> {
    if let Kind::ComputedPropertyName(..) = &n.kind {
        return Some(Header { tag: Tag::ComputedPropertyName, span: n.span, flags: context(n.context) });
    }
    if let Kind::ParenthesizedExpression(..) = &n.kind {
        return Some(Header { tag: Tag::ParenthesizedExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::ParenthesizedType(..) = &n.kind {
        return Some(Header { tag: Tag::ParenthesizedType, span: n.span, flags: context(n.context) });
    }
    if let Kind::VariableStatement(..) = &n.kind {
        return Some(Header { tag: Tag::VariableStatement, span: n.span, flags: context(n.context) });
    }
    if let Kind::VariableDeclarationList(p0, _, p2) = &n.kind {
        return Some(Header { tag: Tag::VariableDeclarationList, span: n.span, flags: Flags { declaration: Some(*p0), missing: *p2, ..context(n.context) } });
    }
    if let Kind::VariableDeclaration { .. } = &n.kind {
        return Some(Header { tag: Tag::VariableDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::BindingElement { .. } = &n.kind {
        return Some(Header { tag: Tag::BindingElement, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_16(n: &Node) -> Option<Header> {
    if let Kind::DotDotDotToken = &n.kind {
        return Some(Header { tag: Tag::DotDotDotToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::ExclamationToken = &n.kind {
        return Some(Header { tag: Tag::ExclamationToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::QuestionToken = &n.kind {
        return Some(Header { tag: Tag::QuestionToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::ColonToken = &n.kind {
        return Some(Header { tag: Tag::ColonToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::ReadonlyKeyword = &n.kind {
        return Some(Header { tag: Tag::ReadonlyKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::PlusToken = &n.kind {
        return Some(Header { tag: Tag::PlusToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::MinusToken = &n.kind {
        return Some(Header { tag: Tag::MinusToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocAllType = &n.kind {
        return Some(Header { tag: Tag::JSDocAllType, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]
fn ordinary_17(n: &Node) -> Option<Header> {
    if let Kind::JsDocUnknownType = &n.kind {
        return Some(Header { tag: Tag::JSDocUnknownType, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsDocNamepathType = &n.kind {
        return Some(Header { tag: Tag::JSDocNamepathType, span: n.span, flags: context(n.context) });
    }
    if let Kind::Operator(p0) = &n.kind {
        let Some(tag) = select_operator(*p0) else { return None };
        return Some(Header { tag, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportKeyword = &n.kind {
        return Some(Header { tag: Tag::ImportKeyword, span: n.span, flags: context(n.context) });
    }
    if let Kind::MetaProperty { .. } = &n.kind {
        return Some(Header { tag: Tag::MetaProperty, span: n.span, flags: context(n.context) });
    }
    if let Kind::QualifiedName { .. } = &n.kind {
        return Some(Header { tag: Tag::QualifiedName, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxOpeningElement(..) = &n.kind {
        return Some(Header { tag: Tag::JsxOpeningElement, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxSelfClosingElement(..) = &n.kind {
        return Some(Header { tag: Tag::JsxSelfClosingElement, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_18(n: &Node) -> Option<Header> {
    if let Kind::JsxElement(..) = &n.kind {
        return Some(Header { tag: Tag::JsxElement, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxFragment(..) = &n.kind {
        return Some(Header { tag: Tag::JsxFragment, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxExpression(..) = &n.kind {
        return Some(Header { tag: Tag::JsxExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxAttributes(..) = &n.kind {
        return Some(Header { tag: Tag::JsxAttributes, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxAttribute(..) = &n.kind {
        return Some(Header { tag: Tag::JsxAttribute, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxSpreadAttribute(..) = &n.kind {
        return Some(Header { tag: Tag::JsxSpreadAttribute, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxText(..) = &n.kind {
        return Some(Header { tag: Tag::JsxText, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxOpeningFragment = &n.kind {
        return Some(Header { tag: Tag::JsxOpeningFragment, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_19(n: &Node) -> Option<Header> {
    if let Kind::JsxClosingFragment = &n.kind {
        return Some(Header { tag: Tag::JsxClosingFragment, span: n.span, flags: context(n.context) });
    }
    if let Kind::JsxNamespacedName { .. } = &n.kind {
        return Some(Header { tag: Tag::JsxNamespacedName, span: n.span, flags: context(n.context) });
    }
    if let Kind::PropertyAccessExpression { .. } = &n.kind {
        return Some(Header { tag: Tag::PropertyAccessExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::ElementAccessExpression(..) = &n.kind {
        return Some(Header { tag: Tag::ElementAccessExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::QuestionDotToken = &n.kind {
        return Some(Header { tag: Tag::QuestionDotToken, span: n.span, flags: context(n.context) });
    }
    if let Kind::NonNullExpression(..) = &n.kind {
        return Some(Header { tag: Tag::NonNullExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::ClassDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::ClassDeclaration, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_20(n: &Node) -> Option<Header> {
    if let Kind::ClassExpression(..) = &n.kind {
        return Some(Header { tag: Tag::ClassExpression, span: n.span, flags: context(n.context) });
    }
    if let Kind::InterfaceDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::InterfaceDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::HeritageClause(..) = &n.kind {
        return Some(Header { tag: Tag::HeritageClause, span: n.span, flags: context(n.context) });
    }
    if let Kind::HeritageBase(..) = &n.kind {
        return Some(Header { tag: Tag::ExpressionWithTypeArguments, span: n.span, flags: context(n.context) });
    }
    if let Kind::ExpressionWithTypeArguments(..) = &n.kind {
        return Some(Header { tag: Tag::ExpressionWithTypeArguments, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_21(n: &Node) -> Option<Header> {
    if let Kind::JsxClosingElement(..) = &n.kind {
        return Some(Header { tag: Tag::JsxClosingElement, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportSpecifier { .. } = &n.kind {
        return Some(Header { tag: Tag::ImportSpecifier, span: n.span, flags: context(n.context) });
    }
    if let Kind::ExportSpecifier { .. } = &n.kind {
        return Some(Header { tag: Tag::ExportSpecifier, span: n.span, flags: context(n.context) });
    }
    if let Kind::NamedImports(..) = &n.kind {
        return Some(Header { tag: Tag::NamedImports, span: n.span, flags: context(n.context) });
    }
    if let Kind::NamedExports(..) = &n.kind {
        return Some(Header { tag: Tag::NamedExports, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportClause { .. } = &n.kind {
        return Some(Header { tag: Tag::ImportClause, span: n.span, flags: context(n.context) });
    }
    if let Kind::NamespaceImport(..) = &n.kind {
        return Some(Header { tag: Tag::NamespaceImport, span: n.span, flags: context(n.context) });
    }
    if let Kind::NamespaceExport(..) = &n.kind {
        return Some(Header { tag: Tag::NamespaceExport, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_22(n: &Node) -> Option<Header> {
    if let Kind::ExportAssignment(..) = &n.kind {
        return Some(Header { tag: Tag::ExportAssignment, span: n.span, flags: context(n.context) });
    }
    if let Kind::ExternalModuleReference(..) = &n.kind {
        return Some(Header { tag: Tag::ExternalModuleReference, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportEqualsDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::ImportEqualsDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::ImportDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::ImportDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::ExportDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::ExportDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::NamespaceExportDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::NamespaceExportDeclaration, span: n.span, flags: context(n.context) });
    }
    if let Kind::SingleParameter(..) = &n.kind {
        return Some(Header { tag: Tag::Parameter, span: n.span, flags: context(n.context) });
    }
    if let Kind::Decorator(..) = &n.kind {
        return Some(Header { tag: Tag::Decorator, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_23(n: &Node) -> Option<Header> {
    if let Kind::Parameter { .. } = &n.kind {
        return Some(Header { tag: Tag::Parameter, span: n.span, flags: context(n.context) });
    }
    if let Kind::ClassStaticBlockDeclaration(..) = &n.kind {
        return Some(Header { tag: Tag::ClassStaticBlockDeclaration, span: n.span, flags: context(n.context) });
    }
    None
}

#[rustfmt::skip]
fn ordinary_24(n: &Node) -> Option<Header> {
    if let Kind::TypeParameter { .. } = &n.kind {
        return Some(Header { tag: Tag::TypeParameter, span: n.span, flags: context(n.context) });
    }
    None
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
fn direct_0(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::Identifier = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(9), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::PrivateIdentifier = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(9), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::ImportAttribute(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(77, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::ImportAttributes(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(68), value: Value::Token(Some(if *p0 { TokenKind::KwAssert } else { TokenKind::KwWith })) }),
            1 => Some(many(47, Some(p1))),
            2 => Some(Field { role: Role(29), value: Value::Flag(*p2) }),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_1(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::ImportType { argument: p0, attributes: p1, qualifier: p2, arguments: p3 } = &n.kind {
        return match slot {
            0 => Some(one(75, Some(Handle::Arena(*p0)))),
            1 => Some(one(53, handle(*p1))),
            2 => Some(one(76, handle(*p2))),
            3 => Some(optional_many(12, p3)),
            4 => Some(Field { role: Role(18), value: Value::Flag(false) }),
            _ => None,
        };
    }
    if let Kind::MappedType { readonly: p0, parameter: p1, name: p2, question: p3, ty: p4, members: p5 } = &n.kind {
        return match slot {
            0 => Some(one(90, handle(*p0))),
            1 => Some(one(82, Some(Handle::Arena(*p1)))),
            2 => Some(one(91, handle(*p2))),
            3 => Some(one(5, handle(*p3))),
            4 => Some(one(6, handle(*p4))),
            5 => Some(many(8, Some(p5))),
            _ => None,
        };
    }
    if let Kind::TypePredicate { modifier: p0, subject: p1, ty: p2 } = &n.kind {
        return match slot {
            0 => Some(one(70, handle(*p0))),
            1 => Some(one(71, Some(Handle::Arena(*p1)))),
            2 => Some(one(6, handle(*p2))),
            _ => None,
        };
    }
    if let Kind::JsDocFunctionType(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(20, Some(p0))),
            1 => Some(one(6, handle(*p1))),
            2 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::JsDocParameter(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(3, None)),
            2 => Some(one(4, handle(*p0))),
            3 => Some(one(5, None)),
            4 => Some(one(6, Some(Handle::Arena(*p1)))),
            5 => Some(one(7, None)),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_2(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::JsDocVariadicType(p0) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::JsDocOptionalType(p0) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ModuleDeclaration { name: p0, body: p1, namespace_keyword: _, nested_namespace: _, global_augmentation: _ } = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(one(21, handle(*p1))),
            _ => None,
        };
    }
    if let Kind::ModuleBlock(p0) = &n.kind {
        return match slot {
            0 => Some(many(0, Some(p0))),
            _ => None,
        };
    }
    if let Kind::EnumDeclaration(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(many(8, Some(p1))),
            _ => None,
        };
    }
    if let Kind::EnumMember(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(7, handle(*p1))),
            _ => None,
        };
    }
    if let Kind::TypeReference(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(17, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            _ => None,
        };
    }
    if let Kind::TypeQuery(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(74, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_3(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::TypeOperator(p0, p1) = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(88), value: Value::Token(Some(match p0 {
                TypeOperator::Keyof => TokenKind::KwKeyof,
                TypeOperator::Unique => TokenKind::KwUnique,
                TypeOperator::Readonly => TokenKind::KwReadonly,
            })) }),
            1 => Some(one(6, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_4(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::NoSubstitutionTemplateLiteral = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::TemplateHead = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::TemplateMiddle = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::TemplateTail = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(62), value: Value::Derived }),
            2 => Some(Field { role: Role(63), value: Value::Derived }),
            3 => Some(Field { role: Role(61), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::TemplateExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(64, Some(Handle::Arena(*p0)))),
            1 => Some(many(65, Some(p1))),
            _ => None,
        };
    }
    if let Kind::TemplateSpan(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(66, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::TemplateLiteralType(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(64, Some(Handle::Arena(*p0)))),
            1 => Some(many(65, Some(p1))),
            _ => None,
        };
    }
    if let Kind::TemplateLiteralTypeSpan(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(one(66, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_5(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::LiteralType(p0) = &n.kind {
        return match slot {
            0 => Some(one(66, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ArrayType(p0) = &n.kind {
        return match slot {
            0 => Some(one(85, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::IndexedAccessType(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(86, Some(Handle::Arena(*p0)))),
            1 => Some(one(87, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::JsDocNullableType(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(Field { role: Role(89), value: Value::Flag(*p1) }),
            _ => None,
        };
    }
    if let Kind::OptionalType(p0) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::RestType(p0) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::NamedTupleMember { dots: p0, name: p1, question: p2, ty: p3 } = &n.kind {
        return match slot {
            0 => Some(one(3, handle(*p0))),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            2 => Some(one(5, handle(*p2))),
            3 => Some(one(6, Some(Handle::Arena(*p3)))),
            _ => None,
        };
    }
    if let Kind::JsDocNonNullableType(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(Field { role: Role(89), value: Value::Flag(*p1) }),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_6(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::InferType(p0) = &n.kind {
        return match slot {
            0 => Some(one(82, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::TypeAssertionExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            1 => Some(one(10, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::PrefixUnaryExpression { operator: p0, operand: p1 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(88), value: Value::Token(Some(*p0)) }),
            1 => Some(one(107, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::PostfixUnaryExpression { operator: p0, operand: p1 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(88), value: Value::Token(Some(*p0)) }),
            1 => Some(one(107, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::AwaitExpression(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::DeleteExpression(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::TypeOfExpression(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::VoidExpression(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_7(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::NumericLiteral = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(59), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::BigIntLiteral = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::StringLiteral { extended_unicode_escape: p0 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(60), value: Value::Derived }),
            2 => Some(Field { role: Role(61), value: Value::Flag(*p0) }),
            _ => None,
        };
    }
    if let Kind::RegularExpressionLiteral = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::ReturnStatement(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, handle(*p0))),
            _ => None,
        };
    }
    if let Kind::ThrowStatement(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ExpressionStatement(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_8(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::IfStatement(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(32, Some(Handle::Arena(*p1)))),
            2 => Some(one(33, handle(*p2))),
            _ => None,
        };
    }
    if let Kind::WithStatement(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(28, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::LabeledStatement(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(34, Some(Handle::Arena(*p0)))),
            1 => Some(one(28, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::WhileStatement(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(28, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::DoStatement(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(28, Some(Handle::Arena(*p0)))),
            1 => Some(one(10, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::ForStatement(p0, p1, p2, p3) = &n.kind {
        return match slot {
            0 => Some(one(7, handle(*p0))),
            1 => Some(one(35, handle(*p1))),
            2 => Some(one(36, handle(*p2))),
            3 => Some(one(28, Some(Handle::Arena(*p3)))),
            _ => None,
        };
    }
    if let Kind::ForInStatement(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(7, Some(Handle::Arena(*p0)))),
            1 => Some(one(10, Some(Handle::Arena(*p1)))),
            2 => Some(one(28, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_9(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::SwitchStatement(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(37, Some(Handle::Arena(*p1)))),
            2 => Some(Field { role: Role(38), value: Value::Flag(false) }),
            _ => None,
        };
    }
    if let Kind::CaseBlock(p0) = &n.kind {
        return match slot {
            0 => Some(many(39, Some(p0))),
            _ => None,
        };
    }
    if let Kind::CaseClause(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(many(0, Some(p1))),
            _ => None,
        };
    }
    if let Kind::DefaultClause(p0) = &n.kind {
        return match slot {
            0 => Some(many(0, Some(p0))),
            _ => None,
        };
    }
    if let Kind::TryStatement(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(40, Some(Handle::Arena(*p0)))),
            1 => Some(one(41, handle(*p1))),
            2 => Some(one(42, handle(*p2))),
            _ => None,
        };
    }
    if let Kind::CatchClause(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(43, handle(*p0))),
            1 => Some(one(44, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::BreakStatement(p0) = &n.kind {
        return match slot {
            0 => Some(one(34, handle(*p0))),
            _ => None,
        };
    }
    if let Kind::ContinueStatement(p0) = &n.kind {
        return match slot {
            0 => Some(one(34, handle(*p0))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_10(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::YieldExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(23, handle(*p0))),
            1 => Some(one(10, handle(*p1))),
            _ => None,
        };
    }
    if let Kind::BinaryExpression(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(72, Some(Handle::Arena(*p0)))),
            1 => Some(one(101, Some(Handle::Arena(*p1)))),
            2 => Some(one(73, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::AsExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(6, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::SatisfiesExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(6, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::ConditionalExpression(p0, p1, p2, p3, p4) = &n.kind {
        return match slot {
            0 => Some(one(35, Some(Handle::Arena(*p0)))),
            1 => Some(one(5, Some(Handle::Arena(*p1)))),
            2 => Some(one(102, Some(Handle::Arena(*p2)))),
            3 => Some(one(103, Some(Handle::Arena(*p3)))),
            4 => Some(one(104, Some(Handle::Arena(*p4)))),
            5 => Some(Field { role: Role(105), value: Value::Derived }),
            6 => Some(Field { role: Role(106), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::ConditionalType(p0, p1, p2, p3) = &n.kind {
        return match slot {
            0 => Some(one(78, Some(Handle::Arena(*p0)))),
            1 => Some(one(79, Some(Handle::Arena(*p1)))),
            2 => Some(one(80, Some(Handle::Arena(*p2)))),
            3 => Some(one(81, Some(Handle::Arena(*p3)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_11(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::IndexSignature(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(many(20, Some(p0))),
            2 => Some(one(6, handle(*p1))),
            3 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::CallSignature(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(optional_many(19, p0)),
            1 => Some(many(20, Some(p1))),
            2 => Some(one(6, handle(*p2))),
            3 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::ConstructSignature(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(optional_many(19, p0)),
            1 => Some(many(20, Some(p1))),
            2 => Some(one(6, handle(*p2))),
            3 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::GetAccessor(p0, p1, p2, p3, p4) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(many(20, Some(p2))),
            4 => Some(one(6, handle(*p3))),
            5 => Some(one(21, handle(*p4))),
            6 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::SetAccessor(p0, p1, p2, p3, p4) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(many(20, Some(p2))),
            4 => Some(one(6, handle(*p3))),
            5 => Some(one(21, handle(*p4))),
            6 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::TypeAliasDeclaration(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(one(6, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_12(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::FunctionType { type_parameters: p0, parameters: p1, result: p2 } = &n.kind {
        return match slot {
            0 => Some(optional_many(19, p0)),
            1 => Some(many(20, Some(p1))),
            2 => Some(one(6, Some(Handle::Arena(*p2)))),
            3 => Some(Field { role: Role(2), value: Value::Derived }),
            4 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::SpreadElement(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::SpreadAssignment(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_13(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::Block(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(0, Some(p0))),
            1 => Some(Field { role: Role(29), value: Value::Flag(*p1) }),
            _ => None,
        };
    }
    if let Kind::ArrayLiteralExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(47, Some(p0))),
            1 => Some(Field { role: Role(29), value: Value::Flag(*p1) }),
            _ => None,
        };
    }
    if let Kind::ObjectLiteralExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(96, Some(p0))),
            1 => Some(Field { role: Role(29), value: Value::Flag(*p1) }),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_14(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::TupleType(p0) = &n.kind {
        return match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        };
    }
    if let Kind::IntersectionType(p0) = &n.kind {
        return match slot {
            0 => Some(many(69, Some(p0))),
            _ => None,
        };
    }
    if let Kind::UnionType(p0) = &n.kind {
        return match slot {
            0 => Some(many(69, Some(p0))),
            _ => None,
        };
    }
    if let Kind::TypeLiteral(p0) = &n.kind {
        return match slot {
            0 => Some(many(8, Some(p0))),
            _ => None,
        };
    }
    if let Kind::MethodSignature(p0, p1, p2, p3, p4) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(one(5, handle(*p1))),
            3 => Some(optional_many(19, p2)),
            4 => Some(many(20, Some(p3))),
            5 => Some(one(6, handle(*p4))),
            6 => Some(Field { role: Role(12), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::PropertySignature(p0, p1, p2, p3) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(one(5, handle(*p1))),
            3 => Some(one(6, handle(*p2))),
            4 => Some(one(7, handle(*p3))),
            _ => None,
        };
    }
    if let Kind::ArrayBindingPattern(p0) = &n.kind {
        return match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        };
    }
    if let Kind::ObjectBindingPattern(p0) = &n.kind {
        return match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_15(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::ComputedPropertyName(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ParenthesizedExpression(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ParenthesizedType(p0) = &n.kind {
        return match slot {
            0 => Some(one(6, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::VariableStatement(p0) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(30, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::VariableDeclarationList(_, p1, _) = &n.kind {
        return match slot {
            0 => Some(many(31, Some(p1))),
            _ => None,
        };
    }
    if let Kind::VariableDeclaration { name: p0, bang: p1, ty: p2, init: p3 } = &n.kind {
        return match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(24, handle(*p1))),
            2 => Some(one(6, handle(*p2))),
            3 => Some(one(7, handle(*p3))),
            _ => None,
        };
    }
    if let Kind::BindingElement { dot_dot_dot_token: p0, property_name: p1, name: p2, initializer: p3 } = &n.kind {
        return match slot {
            0 => Some(one(3, handle(*p0))),
            1 => Some(one(46, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            3 => Some(one(7, handle(*p3))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_17(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::JsDocNamepathType = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(6), value: Value::Derived }),
            _ => None,
        };
    }
    if let Kind::MetaProperty { keyword: p0, name: p1 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(57), value: Value::Token(Some(*p0)) }),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::QualifiedName { left: p0, right: p1 } = &n.kind {
        return match slot {
            0 => Some(one(72, Some(Handle::Arena(*p0)))),
            1 => Some(one(73, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::JsxOpeningElement(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(95, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            2 => Some(one(53, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::JsxSelfClosingElement(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(95, Some(Handle::Arena(*p0)))),
            1 => Some(optional_many(12, p1)),
            2 => Some(one(53, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_18(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::JsxElement(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(92, Some(Handle::Arena(*p0)))),
            1 => Some(many(93, Some(p1))),
            2 => Some(one(94, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::JsxFragment(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(one(99, Some(Handle::Arena(*p0)))),
            1 => Some(many(93, Some(p1))),
            2 => Some(one(100, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::JsxExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(3, handle(*p0))),
            1 => Some(one(10, handle(*p1))),
            _ => None,
        };
    }
    if let Kind::JsxAttributes(p0) = &n.kind {
        return match slot {
            0 => Some(many(96, Some(p0))),
            _ => None,
        };
    }
    if let Kind::JsxAttribute(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            1 => Some(one(7, handle(*p1))),
            _ => None,
        };
    }
    if let Kind::JsxSpreadAttribute(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::JsxText(p0) = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(58), value: Value::Derived }),
            1 => Some(Field { role: Role(97), value: Value::Flag(*p0) }),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_19(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::JsxNamespacedName { namespace: p0, name: p1 } = &n.kind {
        return match slot {
            0 => Some(one(98, Some(Handle::Arena(*p0)))),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::PropertyAccessExpression { expression: p0, name: p1 } = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(11, None)),
            2 => Some(one(4, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::ElementAccessExpression(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(one(11, None)),
            2 => Some(one(16, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::NonNullExpression(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ClassDeclaration(p0, p1, p2, p3) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, handle(*p0))),
            2 => Some(optional_many(19, p1)),
            3 => Some(optional_many(67, p2)),
            4 => Some(many(8, Some(p3))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_20(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::ClassExpression(p0, p1, p2, p3, p4) = &n.kind {
        return match slot {
            0 => Some(optional_many(2, p0)),
            1 => Some(one(4, handle(*p1))),
            2 => Some(optional_many(19, p2)),
            3 => Some(optional_many(67, p3)),
            4 => Some(many(8, Some(p4))),
            _ => None,
        };
    }
    if let Kind::InterfaceDeclaration(p0, p1, p2, p3) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(optional_many(19, p1)),
            3 => Some(optional_many(67, p2)),
            4 => Some(many(8, Some(p3))),
            _ => None,
        };
    }
    if let Kind::HeritageClause(p0, p1) = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(68), value: Value::Token(Some(if *p0 { TokenKind::KwExtends } else { TokenKind::KwImplements })) }),
            1 => Some(many(69, Some(p1))),
            _ => None,
        };
    }
    if let Kind::HeritageBase(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(many(12, None)),
            _ => None,
        };
    }
    if let Kind::ExpressionWithTypeArguments(p0, p1) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            1 => Some(many(12, Some(p1))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_21(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::JsxClosingElement(p0) = &n.kind {
        return match slot {
            0 => Some(one(95, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ImportSpecifier { is_type_only: p0, property_name: p1, name: p2 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(45), value: Value::Flag(*p0) }),
            1 => Some(one(46, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::ExportSpecifier { is_type_only: p0, property_name: p1, name: p2 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(45), value: Value::Flag(*p0) }),
            1 => Some(one(46, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::NamedImports(p0) = &n.kind {
        return match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        };
    }
    if let Kind::NamedExports(p0) = &n.kind {
        return match slot {
            0 => Some(many(47, Some(p0))),
            _ => None,
        };
    }
    if let Kind::ImportClause { phase: p0, name: p1, named_bindings: p2 } = &n.kind {
        return match slot {
            0 => Some(Field { role: Role(45), value: Value::Flag(matches!(p0, ImportPhase::TypeOnly)) }),
            1 => Some(Field { role: Role(48), value: Value::Token(match p0 {
                ImportPhase::Ordinary => None,
                ImportPhase::TypeOnly => Some(TokenKind::KwType),
                ImportPhase::Deferred => Some(TokenKind::KwDefer),
            }) }),
            2 => Some(one(4, handle(*p1))),
            3 => Some(one(49, handle(*p2))),
            _ => None,
        };
    }
    if let Kind::NamespaceImport(p0) = &n.kind {
        return match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::NamespaceExport(p0) = &n.kind {
        return match slot {
            0 => Some(one(4, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_22(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::ExportAssignment(p0, p1) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(Field { role: Role(56), value: Value::Flag(*p0) }),
            2 => Some(one(10, Some(Handle::Arena(*p1)))),
            _ => None,
        };
    }
    if let Kind::ExternalModuleReference(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::ImportEqualsDeclaration(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            2 => Some(Field { role: Role(45), value: Value::Flag(*p1) }),
            3 => Some(one(54, Some(Handle::Arena(*p2)))),
            _ => None,
        };
    }
    if let Kind::ImportDeclaration(p0, p1, p2) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(50, handle(*p0))),
            2 => Some(one(51, Some(Handle::Arena(*p1)))),
            3 => Some(Field { role: Role(52), value: Value::Derived }),
            4 => Some(one(53, handle(*p2))),
            _ => None,
        };
    }
    if let Kind::ExportDeclaration(p0, p1, p2, p3) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(Field { role: Role(45), value: Value::Flag(*p0) }),
            2 => Some(one(55, handle(*p1))),
            3 => Some(one(51, handle(*p2))),
            4 => Some(Field { role: Role(52), value: Value::Derived }),
            5 => Some(one(53, handle(*p3))),
            _ => None,
        };
    }
    if let Kind::NamespaceExportDeclaration(p0) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(4, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    if let Kind::SingleParameter(p0) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(3, None)),
            2 => Some(one(4, Some(Handle::Arena(*p0)))),
            3 => Some(one(5, None)),
            4 => Some(one(6, None)),
            5 => Some(one(7, None)),
            _ => None,
        };
    }
    if let Kind::Decorator(p0) = &n.kind {
        return match slot {
            0 => Some(one(10, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_23(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::Parameter { modifiers: p0, dots: p1, name: p2, question: p3, ty: p4, init: p5 } = &n.kind {
        return match slot {
            0 => Some(optional_many(2, p0)),
            1 => Some(one(3, handle(*p1))),
            2 => Some(one(4, Some(Handle::Arena(*p2)))),
            3 => Some(one(5, handle(*p3))),
            4 => Some(one(6, handle(*p4))),
            5 => Some(one(7, handle(*p5))),
            _ => None,
        };
    }
    if let Kind::ClassStaticBlockDeclaration(p0) = &n.kind {
        return match slot {
            0 => Some(many(2, None)),
            1 => Some(one(21, Some(Handle::Arena(*p0)))),
            _ => None,
        };
    }
    None
}

#[rustfmt::skip]
fn direct_24(n: &Node, slot: usize) -> Option<Field<'_>> {
    if let Kind::TypeParameter { modifiers: p0, name: p1, constraint: p2, default_type: p3, expression: p4 } = &n.kind {
        return match slot {
            0 => Some(optional_many(2, p0)),
            1 => Some(one(4, Some(Handle::Arena(*p1)))),
            2 => Some(one(83, handle(*p2))),
            3 => Some(one(84, handle(*p3))),
            4 => Some(one(10, handle(*p4))),
            _ => None,
        };
    }
    None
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
