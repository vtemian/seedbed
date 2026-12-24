use std::io;
use std::mem::discriminant;

use seedbed_typescript::DelimitedRule::{
    Arguments, GenericArrowHead, JsdocParameters, ParameterList, ParenthesizedHead, TypeArguments,
    TypeArgumentsInExpression, TypeParameters,
};
use seedbed_typescript::full::Kind::{
    ArrayLiteralExpression, BinaryExpression, ConstructorType, FunctionType, JsxNamespacedName,
    MetaProperty, NamespaceExport, NamespaceImport, ObjectLiteralExpression, ParenArrow,
    QualifiedName, SimpleArrow,
};
use seedbed_typescript::full::file::{FileKind, first_pass};
use seedbed_typescript::{
    AccessRule, ChainRule, ItemsRule, Mode, NodeRule, ParseError, Rule, Span, TerminatorRule,
    TokenKind, full, scan_bigint,
};

use super::{identifier_value, numeric_flags, spelling, string_units};

#[path = "full/checked.rs"]
mod checked;

fn flags(
    ctx: full::Context,
    optional: bool,
    declaration: Option<(full::DeclarationKind, bool)>,
) -> String {
    flags_for(ctx, optional, declaration, None)
}

fn flags_for(
    ctx: full::Context,
    optional: bool,
    declaration: Option<(full::DeclarationKind, bool)>,
    kind: Option<&full::Kind>,
) -> String {
    flags_with_hints(ctx, optional, declaration, kind, (false, false))
}

fn flags_with_hints(
    ctx: full::Context,
    optional: bool,
    declaration: Option<(full::DeclarationKind, bool)>,
    kind: Option<&full::Kind>,
    (dynamic, meta): (bool, bool),
) -> String {
    let (ns, nested, global) = if let Some(full::Kind::ModuleDeclaration {
        namespace_keyword,
        nested_namespace,
        global_augmentation,
        ..
    }) = kind
    {
        (*namespace_keyword, *nested_namespace, *global_augmentation)
    } else {
        (false, false, false)
    };
    let (form, missing) = match declaration {
        None => ("null", false),
        Some((kind, absent)) => {
            let label = match kind {
                full::DeclarationKind::Var => "\"var\"",
                full::DeclarationKind::Let => "\"let\"",
                full::DeclarationKind::Const => "\"const\"",
                full::DeclarationKind::Using => "\"using\"",
                full::DeclarationKind::AwaitUsing => "\"awaitUsing\"",
            };
            (label, absent)
        }
    };
    format!(
        "{{\"ambient\":{},\"optionalChain\":{optional},\"disallowIn\":{},\
         \"yieldContext\":{},\"decorator\":{},\"awaitContext\":{},\
         \"disallowConditionalTypes\":{},\"inWithStatement\":{},\
         \"possiblyContainsDynamicImport\":{dynamic},\"possiblyContainsImportMeta\":{meta},\
         \"namespaceKeyword\":{ns},\"nestedNamespace\":{nested},\"globalAugmentation\":{global},\
         \"declarationKind\":{form},\"missingDeclarations\":{missing}}}",
        ctx.ambient,
        !ctx.allow_in,
        ctx.yield_context,
        ctx.decorator,
        ctx.await_context,
        !ctx.allow_conditional_type,
        ctx.in_with_statement,
    )
}

fn escaped_text(src: &[u8], span: Span) -> io::Result<String> {
    let raw = spelling(src, span)?;
    let value = identifier_value(src, span)?;
    Ok(format!(r#"["escapedText",[{raw},{value}]]"#))
}

fn operator_kind(k: TokenKind) -> io::Result<&'static str> {
    match crate::name(k) {
        "power" => Ok("AsteriskAsteriskToken"),
        "star" => Ok("AsteriskToken"),
        "slash" => Ok("SlashToken"),
        "percent" => Ok("PercentToken"),
        "plus" => Ok("PlusToken"),
        "minus" => Ok("MinusToken"),
        "leftShift" => Ok("LessThanLessThanToken"),
        "rightShift" => Ok("GreaterThanGreaterThanToken"),
        "unsignedRightShift" => Ok("GreaterThanGreaterThanGreaterThanToken"),
        "less" => Ok("LessThanToken"),
        "greater" => Ok("GreaterThanToken"),
        "lessEqual" => Ok("LessThanEqualsToken"),
        "greaterEqual" => Ok("GreaterThanEqualsToken"),
        "kwInstanceof" => Ok("InstanceOfKeyword"),
        "kwIn" => Ok("InKeyword"),
        "equalEqual" => Ok("EqualsEqualsToken"),
        "notEqual" => Ok("ExclamationEqualsToken"),
        "strictEqual" => Ok("EqualsEqualsEqualsToken"),
        "strictNotEqual" => Ok("ExclamationEqualsEqualsToken"),
        "ampersand" => Ok("AmpersandToken"),
        "caret" => Ok("CaretToken"),
        "bar" => Ok("BarToken"),
        "logicalAnd" => Ok("AmpersandAmpersandToken"),
        "logicalOr" => Ok("BarBarToken"),
        "nullish" => Ok("QuestionQuestionToken"),
        "comma" => Ok("CommaToken"),
        "equal" => Ok("EqualsToken"),
        "plusAssign" => Ok("PlusEqualsToken"),
        "minusAssign" => Ok("MinusEqualsToken"),
        "starAssign" => Ok("AsteriskEqualsToken"),
        "powerAssign" => Ok("AsteriskAsteriskEqualsToken"),
        "slashAssign" => Ok("SlashEqualsToken"),
        "percentAssign" => Ok("PercentEqualsToken"),
        "leftShiftAssign" => Ok("LessThanLessThanEqualsToken"),
        "rightShiftAssign" => Ok("GreaterThanGreaterThanEqualsToken"),
        "unsignedRightShiftAssign" => Ok("GreaterThanGreaterThanGreaterThanEqualsToken"),
        "ampersandAssign" => Ok("AmpersandEqualsToken"),
        "barAssign" => Ok("BarEqualsToken"),
        "caretAssign" => Ok("CaretEqualsToken"),
        "logicalAndAssign" => Ok("AmpersandAmpersandEqualsToken"),
        "logicalOrAssign" => Ok("BarBarEqualsToken"),
        "nullishAssign" => Ok("QuestionQuestionEqualsToken"),
        _ => Err(io::Error::other("expected a binary operator")),
    }
}

fn modifier_kind(k: TokenKind) -> io::Result<&'static str> {
    Ok(match crate::name(k) {
        "kwAbstract" => "AbstractKeyword",
        "kwAccessor" => "AccessorKeyword",
        "kwAsync" => "AsyncKeyword",
        "kwConst" => "ConstKeyword",
        "kwDeclare" => "DeclareKeyword",
        "kwDefault" => "DefaultKeyword",
        "kwExport" => "ExportKeyword",
        "kwIn" => "InKeyword",
        "kwOut" => "OutKeyword",
        "kwOverride" => "OverrideKeyword",
        "kwPrivate" => "PrivateKeyword",
        "kwProtected" => "ProtectedKeyword",
        "kwPublic" => "PublicKeyword",
        "kwReadonly" => "ReadonlyKeyword",
        "kwStatic" => "StaticKeyword",
        _ => return Err(io::Error::other("expected a modifier keyword")),
    })
}

fn keyword_kind(k: TokenKind) -> io::Result<&'static str> {
    Ok(match crate::name(k) {
        "kwAny" => "AnyKeyword",
        "kwUnknown" => "UnknownKeyword",
        "kwString" => "StringKeyword",
        "kwNumber" => "NumberKeyword",
        "kwBigint" => "BigIntKeyword",
        "kwSymbol" => "SymbolKeyword",
        "kwBoolean" => "BooleanKeyword",
        "kwUndefined" => "UndefinedKeyword",
        "kwNever" => "NeverKeyword",
        "kwObject" => "ObjectKeyword",
        "kwVoid" => "VoidKeyword",
        _ => return Err(io::Error::other("expected a type keyword")),
    })
}

fn node_by_id(src: &[u8], state: &full::Parser, id: full::NodeId) -> io::Result<String> {
    let node = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    node_json(src, state, node)
}

fn items_json(src: &[u8], state: &full::Parser, items: &full::Items) -> io::Result<String> {
    items_with_flags(src, state, items, false)
}

fn items_with_flags(
    src: &[u8],
    state: &full::Parser,
    items: &full::Items,
    ambient: bool,
) -> io::Result<String> {
    let Span { start, stop } = items.span;
    if start > stop || stop > src.len() {
        return Err(io::Error::other("invalid full list span"));
    }
    let mut values = String::new();
    for &id in &items.values {
        if !values.is_empty() {
            values.push(',');
        }
        let value = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
        values.push_str(&node_with_flags(src, state, value, ambient)?);
    }
    let trailing = items.trailing_comma;
    Ok(format!(
        r#"{{"span":[{start},{stop}],"values":[{values}],"trailingComma":{trailing}}}"#
    ))
}

fn specifier_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (full::Kind::ImportSpecifier {
        is_type_only,
        property_name,
        name,
    }
    | full::Kind::ExportSpecifier {
        is_type_only,
        property_name,
        name,
    }) = *kind
    else {
        return Err(io::Error::other("expected a module specifier"));
    };
    let label = if matches!(kind, full::Kind::ImportSpecifier { .. }) {
        "ImportSpecifier"
    } else {
        "ExportSpecifier"
    };
    let key = match property_name {
        Some(id) => node_by_id(src, state, id)?,
        None => String::from("null"),
    };
    let value = node_by_id(src, state, name)?;
    let fields =
        format!(r#"["isTypeOnly",{is_type_only}],["propertyName",{key}],["name",{value}]"#);
    Ok((label, fields))
}

fn clause_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let full::Kind::ImportClause {
        phase,
        name,
        named_bindings,
    } = *kind
    else {
        return Err(io::Error::other("expected an import clause"));
    };
    let (typed, word) = match phase {
        full::ImportPhase::Ordinary => (false, "null"),
        full::ImportPhase::TypeOnly => (true, r#""kwType""#),
        full::ImportPhase::Deferred => (false, r#""kwDefer""#),
    };
    let name = match name {
        Some(id) => identifier_json(src, state, id)?,
        None => String::from("null"),
    };
    let group = match named_bindings {
        Some(id) => node_by_id(src, state, id)?,
        None => String::from("null"),
    };
    let fields = format!(
        r#"["isTypeOnly",{typed}],["phaseModifier",{word}],["name",{name}],["namedBindings",{group}]"#
    );
    Ok(("ImportClause", fields))
}

fn namespace_fields(
    src: &[u8],
    state: &full::Parser,
    owner: &full::Kind,
    id: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let name = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    let kind = match (owner, &name.kind) {
        (full::Kind::NamespaceImport(_), full::Kind::Identifier) => "NamespaceImport",
        (
            full::Kind::NamespaceExport(_),
            full::Kind::Identifier | full::Kind::StringLiteral { .. },
        ) => "NamespaceExport",
        _ => return Err(io::Error::other("invalid namespace name")),
    };
    let value = node_json(src, state, name)?;
    Ok((kind, format!(r#"["name",{value}]"#)))
}

fn numeric_fields(src: &[u8], span: Span) -> io::Result<String> {
    let raw = spelling(src, span)?;
    let bits = numeric_flags(src, span)?;
    Ok(format!(r#"["text",{raw}],["numericLiteralFlags",{bits}]"#))
}

fn string_fields(src: &[u8], span: Span, expected: bool) -> io::Result<String> {
    let raw = spelling(src, span)?;
    let (units, extended) = string_units(src, span)?;
    if extended != expected {
        return Err(io::Error::other("mismatched string escape flag"));
    }
    Ok(format!(
        r#"["text",[{raw},[{units}]]],["singleQuote",null],["hasExtendedUnicodeEscape",{extended}]"#
    ))
}

fn template_fragment(
    src: &[u8],
    span: Span,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (name, result) = if matches!(kind, full::Kind::TemplateHead) {
        (
            "TemplateHead",
            crate::scan_template_head(src, span.start, true),
        )
    } else if matches!(kind, full::Kind::TemplateMiddle) {
        (
            "TemplateMiddle",
            crate::scan_template_middle(src, span.start, true),
        )
    } else if matches!(kind, full::Kind::TemplateTail) {
        (
            "TemplateTail",
            crate::scan_template_tail(src, span.start, true),
        )
    } else if matches!(kind, full::Kind::NoSubstitutionTemplateLiteral) {
        (
            "NoSubstitutionTemplateLiteral",
            crate::scan_no_substitution_template(src, span.start, true),
        )
    } else {
        return Err(io::Error::other("expected a template fragment"));
    };
    let Ok(Some(lit)) = result else {
        return Err(io::Error::other("invalid template literal"));
    };
    if lit.span.start != span.start || lit.span.stop != span.stop {
        return Err(io::Error::other("mismatched template literal span"));
    }
    let units = crate::template_value(src, &lit)?.join(",");
    let raw = spelling(src, span)?;
    let delimiter = match lit.delimiter {
        crate::TemplateDelimiter::Backtick => 1,
        crate::TemplateDelimiter::Substitution => 2,
    };
    let body = spelling(
        src,
        Span {
            start: span.start + 1,
            stop: span.stop - delimiter,
        },
    )?;
    let e = lit.flags.escapes;
    let bits = u16::from(e.braced) * 8
        + u16::from(e.fixed) * 1024
        + u16::from(lit.flags.issue.is_some()) * 2048
        + u16::from(e.hex) * 4096;
    let extended = if e.braced { "true" } else { "null" };
    let fields = format!(
        r#"["text",[{raw},[{units}]]],["rawText",{body}],["templateFlags",{bits}],["hasExtendedUnicodeEscape",{extended}]"#
    );
    Ok((name, fields))
}

fn template_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::TemplateExpression(id, ref spans)
    | full::Kind::TemplateLiteralType(id, ref spans) = node.kind
    {
        let name = if matches!(node.kind, full::Kind::TemplateExpression(..)) {
            "TemplateExpression"
        } else {
            "TemplateLiteralType"
        };
        let head = node_by_id(src, state, id)?;
        let values = items_json(src, state, spans)?;
        return Ok((
            name,
            format!(r#"["head",{head}],["templateSpans",{values}]"#),
        ));
    }
    if let full::Kind::TemplateSpan(value, lit) | full::Kind::TemplateLiteralTypeSpan(value, lit) =
        node.kind
    {
        let (name, field) = if matches!(node.kind, full::Kind::TemplateSpan(..)) {
            ("TemplateSpan", "expression")
        } else {
            ("TemplateLiteralTypeSpan", "type")
        };
        let child = node_by_id(src, state, value)?;
        let literal = node_by_id(src, state, lit)?;
        return Ok((
            name,
            format!(r#"["{field}",{child}],["literal",{literal}]"#),
        ));
    }
    template_fragment(src, node.span, &node.kind)
}

fn type_operator_fields(
    src: &[u8],
    state: &full::Parser,
    op: full::TypeOperator,
    id: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let key = crate::name(match op {
        full::TypeOperator::Keyof => TokenKind::KwKeyof,
        full::TypeOperator::Unique => TokenKind::KwUnique,
        full::TypeOperator::Readonly => TokenKind::KwReadonly,
    });
    let ty = node_by_id(src, state, id)?;
    Ok((
        "TypeOperator",
        format!(r#"["operator","{key}"],["type",{ty}]"#),
    ))
}

fn tuple_type_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::NamedTupleMember {
        dots,
        name,
        question,
        ty,
    } = *kind
    {
        let dots = optional_node(src, state, dots)?;
        let name = node_by_id(src, state, name)?;
        let question = optional_node(src, state, question)?;
        let ty = node_by_id(src, state, ty)?;
        let fields = format!(
            r#"["dotDotDotToken",{dots}],["name",{name}],["questionToken",{question}],["type",{ty}]"#
        );
        return Ok(("NamedTupleMember", fields));
    }
    let (label, id) = if let full::Kind::OptionalType(id) = *kind {
        ("OptionalType", id)
    } else if let full::Kind::RestType(id) = *kind {
        ("RestType", id)
    } else if let full::Kind::JsDocVariadicType(id) = *kind {
        ("JSDocVariadicType", id)
    } else if let full::Kind::JsDocOptionalType(id) = *kind {
        ("JSDocOptionalType", id)
    } else if let full::Kind::ParenthesizedType(id) = *kind {
        ("ParenthesizedType", id)
    } else {
        return Err(io::Error::other("expected a tuple element or group"));
    };
    let value = node_by_id(src, state, id)?;
    Ok((label, format!(r#"["type",{value}]"#)))
}

fn postfix_type_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::ArrayType(id) = *kind {
        let value = node_by_id(src, state, id)?;
        return Ok(("ArrayType", format!(r#"["elementType",{value}]"#)));
    }
    if let full::Kind::IndexedAccessType(object, index) = *kind {
        let base = node_by_id(src, state, object)?;
        let key = node_by_id(src, state, index)?;
        return Ok((
            "IndexedAccessType",
            format!(r#"["objectType",{base}],["indexType",{key}]"#),
        ));
    }
    let (name, id, flag) = if let full::Kind::JsDocNullableType(id, flag) = *kind {
        ("JSDocNullableType", id, flag)
    } else if let full::Kind::JsDocNonNullableType(id, flag) = *kind {
        ("JSDocNonNullableType", id, flag)
    } else {
        return Err(io::Error::other("expected a postfix type"));
    };
    let value = node_by_id(src, state, id)?;
    Ok((name, format!(r#"["type",{value}],["postfix",{flag}]"#)))
}

fn assertion_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let (name, id, ty) = if let full::Kind::TypeAssertionExpression(ty, id) = node.kind {
        ("TypeAssertionExpression", id, ty)
    } else if let full::Kind::AsExpression(id, ty) = node.kind {
        ("AsExpression", id, ty)
    } else if let full::Kind::SatisfiesExpression(id, ty) = node.kind {
        ("SatisfiesExpression", id, ty)
    } else {
        return Err(io::Error::other("expected a type assertion"));
    };
    let value = node_by_id(src, state, id)?;
    let annotation = node_by_id(src, state, ty)?;
    let fields = if matches!(node.kind, full::Kind::TypeAssertionExpression(..)) {
        format!(r#"["type",{annotation}],["expression",{value}]"#)
    } else {
        format!(r#"["expression",{value}],["type",{annotation}]"#)
    };
    Ok((name, fields))
}

fn unary_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let (name, operator, operand) =
        if let full::Kind::PrefixUnaryExpression { operator, operand } = node.kind {
            ("PrefixUnaryExpression", operator, operand)
        } else if let full::Kind::PostfixUnaryExpression { operator, operand } = node.kind {
            ("PostfixUnaryExpression", operator, operand)
        } else {
            return Err(io::Error::other("expected a unary expression"));
        };
    let update = matches!(operator, TokenKind::Increment | TokenKind::Decrement);
    if !update
        && (matches!(node.kind, full::Kind::PostfixUnaryExpression { .. })
            || !matches!(
                operator,
                TokenKind::Plus | TokenKind::Minus | TokenKind::Tilde | TokenKind::Bang
            ))
    {
        return Err(io::Error::other("invalid unary operator"));
    }
    let op = crate::name(operator);
    let value = node_by_id(src, state, operand)?;
    Ok((name, format!(r#"["operator","{op}"],["operand",{value}]"#)))
}

fn meta_fields(
    src: &[u8],
    state: &full::Parser,
    keyword: TokenKind,
    name: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let child = state.node(name).ok_or(io::ErrorKind::InvalidData)?;
    if !matches!(child.kind, full::Kind::Identifier)
        || !matches!(keyword, TokenKind::KwNew | TokenKind::KwImport)
    {
        return Err(io::Error::other("invalid meta-property"));
    }
    let key = crate::name(keyword);
    let value = node_json(src, state, child)?;
    let fields = format!(r#"["keywordToken","{key}"],["name",{value}]"#);
    Ok(("MetaProperty", fields))
}

fn identifier_json(src: &[u8], state: &full::Parser, id: full::NodeId) -> io::Result<String> {
    let child = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    if !matches!(child.kind, full::Kind::Identifier) {
        return Err(io::Error::other("expected an identifier child"));
    }
    node_json(src, state, child)
}

fn this_name(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
    stop: usize,
    ty: Option<full::NodeId>,
) -> io::Result<String> {
    let start = node.span.start;
    if start >= stop || stop > node.span.stop || (ty.is_none() && stop != node.span.stop) {
        return Err(io::Error::other("invalid this parameter"));
    }
    let name = full::Node {
        span: Span { start, stop },
        context: node.context,
        kind: full::Kind::Identifier,
    };
    node_json(src, state, &name)
}

fn probe_child(
    src: &[u8],
    state: &full::Parser,
    id: full::NodeId,
    empty_at: Option<usize>,
) -> io::Result<String> {
    let node = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    if node.span.start == node.span.stop
        && node.context.type_probe
        && matches!(node.kind, full::Kind::Identifier)
        && empty_at == Some(node.span.start)
    {
        return Ok(empty_identifier(node.span.start, node.context));
    }
    node_json(src, state, node)
}

fn type_parameter_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::InferType(id) = node.kind {
        let param = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
        if !matches!(param.kind, full::Kind::TypeParameter { .. })
            || param.span.stop != node.span.stop
        {
            return Err(io::Error::other("expected an infer type parameter"));
        }
        let value = node_json(src, state, param)?;
        return Ok(("InferType", format!(r#"["typeParameter",{value}]"#)));
    }
    let full::Kind::TypeParameter {
        ref modifiers,
        name,
        constraint,
        default_type,
        expression,
    } = node.kind
    else {
        return Err(io::Error::other("expected a type parameter"));
    };
    let mods = match modifiers {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let name = if node.context.type_probe && modifiers.is_none() {
        let child = state.node(name).ok_or(io::ErrorKind::InvalidData)?;
        if !matches!(
            child.kind,
            full::Kind::Identifier | full::Kind::PrivateIdentifier
        ) {
            return Err(io::Error::other("expected an infer parameter name"));
        }
        probe_child(src, state, name, Some(node.span.start))?
    } else {
        identifier_json(src, state, name)?
    };
    let constraint = optional_node(src, state, constraint)?;
    let default = optional_node(src, state, default_type)?;
    let expression = optional_node(src, state, expression)?;
    let fields = format!(
        r#"["modifiers",{mods}],["name",{name}],["constraint",{constraint}],["default",{default}],["expression",{expression}]"#
    );
    Ok(("TypeParameter", fields))
}

fn index_fields(
    src: &[u8],
    state: &full::Parser,
    modifiers: Option<&full::Items>,
    parameters: &full::Items,
    result: Option<full::NodeId>,
) -> io::Result<(&'static str, String)> {
    let mods = match modifiers {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let params = items_json(src, state, parameters)?;
    let ty = optional_node(src, state, result)?;
    let fields = format!(
        r#"["modifiers",{mods}],["parameters",{params}],["type",{ty}],["typeArguments",null]"#
    );
    Ok(("IndexSignature", fields))
}

fn member_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (member, modifiers) = if let full::Kind::ModifiedTypeMember(mods, id) = kind {
        let child = state.node(*id).ok_or(io::ErrorKind::InvalidData)?;
        (&child.kind, Some(mods))
    } else {
        (kind, None)
    };
    if let full::Kind::IndexSignature(ps, result) = member {
        index_fields(src, state, modifiers, ps, *result)
    } else if matches!(
        member,
        full::Kind::GetAccessor(..) | full::Kind::SetAccessor(..)
    ) {
        accessor_fields(src, state, member, modifiers)
    } else {
        named_fields(src, state, member, modifiers)
    }
}

fn anonymous_signature_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (label, types, ps, result) = if let full::Kind::CallSignature(types, ps, result) = kind {
        ("CallSignature", types, ps, result)
    } else if let full::Kind::ConstructSignature(types, ps, result) = kind {
        ("ConstructSignature", types, ps, result)
    } else {
        return Err(io::Error::other("expected a call or construct signature"));
    };
    Ok((
        label,
        signature_fields(src, state, types.as_ref(), ps, *result)?,
    ))
}

fn mapped_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let full::Kind::MappedType {
        readonly,
        parameter,
        name,
        question,
        ty,
        ref members,
    } = node.kind
    else {
        return Err(io::Error::other("expected a mapped type"));
    };
    let ro = optional_node(src, state, readonly)?;
    let param = node_by_id(src, state, parameter)?;
    let name = optional_node(src, state, name)?;
    let question = optional_node(src, state, question)?;
    let ty = optional_node(src, state, ty)?;
    let members = items_json(src, state, members)?;
    let fields = format!(
        r#"["readonlyToken",{ro}],["typeParameter",{param}],["nameType",{name}],["questionToken",{question}],["type",{ty}],["members",{members}]"#
    );
    Ok(("MappedType", fields))
}

fn named_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
    modifiers: Option<&full::Items>,
) -> io::Result<(&'static str, String)> {
    let (label, key, question, rest) =
        if let full::Kind::MethodSignature(key, question, types, ps, result) = kind {
            let tail = signature_fields(src, state, types.as_ref(), ps, *result)?;
            ("MethodSignature", key, question, tail)
        } else {
            let full::Kind::PropertySignature(key, question, ty, init) = kind else {
                return Err(io::Error::other("expected a named signature"));
            };
            let ty = optional_node(src, state, *ty)?;
            let init = optional_node(src, state, *init)?;
            let tail = format!(r#"["type",{ty}],["initializer",{init}]"#);
            ("PropertySignature", key, question, tail)
        };
    let mods = match modifiers {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let name = node_by_id(src, state, *key)?;
    let q = optional_node(src, state, *question)?;
    let fields = format!(r#"["modifiers",{mods}],["name",{name}],["questionToken",{q}],{rest}"#);
    Ok((label, fields))
}

fn parameter_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
    outer: Option<&full::Items>,
) -> io::Result<(&'static str, String)> {
    let (modifiers, dots, name, question, ty, init) = if let full::Kind::ModifiedParameter {
        ref modifiers,
        value,
    } = node.kind
    {
        let child = state.node(value).ok_or(io::ErrorKind::InvalidData)?;
        return parameter_fields(src, state, child, outer.or(Some(modifiers)));
    } else if let full::Kind::SingleParameter(id) = node.kind {
        let name = identifier_json(src, state, id)?;
        (None, None, name, None, None, None)
    } else if let full::Kind::JsDocParameter(name, ty) = node.kind {
        (
            None,
            None,
            optional_node(src, state, name)?,
            None,
            Some(ty),
            None,
        )
    } else if let full::Kind::ThisParameter { name_stop, ty } = node.kind {
        let name = this_name(src, state, node, name_stop, ty)?;
        (None, None, name, None, ty, None)
    } else if let full::Kind::Parameter {
        ref modifiers,
        dots,
        name,
        question,
        ty,
        init,
    } = node.kind
    {
        let start = dots.and_then(|id| state.node(id)).map(|d| d.span.stop);
        let name = probe_child(src, state, name, start)?;
        (modifiers.as_ref(), dots, name, question, ty, init)
    } else {
        return Err(io::Error::other("expected a parameter"));
    };
    let mods = match outer.or(modifiers) {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let dots = optional_node(src, state, dots)?;
    let question = optional_node(src, state, question)?;
    let ty = optional_node(src, state, ty)?;
    let init = match init {
        Some(id) => probe_child(src, state, id, Some(node.span.stop))?,
        None => "null".to_owned(),
    };
    let fields = format!(
        r#"["modifiers",{mods}],["dotDotDotToken",{dots}],["name",{name}],["questionToken",{question}],["type",{ty}],["initializer",{init}]"#
    );
    Ok(("Parameter", fields))
}

fn qualified_fields(
    src: &[u8],
    state: &full::Parser,
    left: full::NodeId,
    right: full::NodeId,
    stop: usize,
) -> io::Result<(&'static str, String)> {
    let left = node_by_id(src, state, left)?;
    let right = probe_child(src, state, right, Some(stop))?;
    let fields = format!(r#"["left",{left}],["right",{right}]"#);
    Ok(("QualifiedName", fields))
}

fn named_type_fields(
    src: &[u8],
    state: &full::Parser,
    name: full::NodeId,
    args: Option<&full::Items>,
    query: bool,
) -> io::Result<(&'static str, String)> {
    let (kind, key) = if query {
        ("TypeQuery", "exprName")
    } else {
        ("TypeReference", "typeName")
    };
    let name = node_by_id(src, state, name)?;
    let args = match args {
        Some(items) => items_json(src, state, items)?,
        None => "null".to_owned(),
    };
    Ok((
        kind,
        format!(r#"["{key}",{name}],["typeArguments",{args}]"#),
    ))
}

fn jsx_value(src: &[u8], state: &full::Parser, id: full::NodeId) -> io::Result<String> {
    let node = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    let Span { start, stop } = node.span;
    let full::Kind::StringLiteral {
        extended_unicode_escape,
    } = node.kind
    else {
        return node_json(src, state, node);
    };
    if start == 0 || src.get(start - 1) != Some(&b'=') {
        return node_json(src, state, node);
    }
    let Ok(Some(found)) = crate::scan_jsx_attribute_string(src, start) else {
        return Err(io::ErrorKind::InvalidData.into());
    };
    if found.start != start || found.stop != stop || extended_unicode_escape {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let raw = spelling(src, node.span)?;
    let units = std::str::from_utf8(&src[start + 1..stop - 1])
        .map_err(io::Error::other)?
        .encode_utf16()
        .map(|unit| unit.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let flags = flags(node.context, false, None);
    Ok(format!(
        r#"{{"kind":"StringLiteral","span":[{start},{stop}],"flags":{flags},"fields":[["text",[{raw},[{units}]]],["singleQuote",null],["hasExtendedUnicodeEscape",false]]}}"#
    ))
}

fn jsx_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::JsxText(white) = node.kind {
        let text = spelling(src, node.span)?;
        return Ok((
            "JsxText",
            format!(r#"["text",{text}],["containsOnlyTriviaWhiteSpaces",{white}]"#),
        ));
    }
    if let full::Kind::JsxAttributes(ref xs) = node.kind {
        let items = items_json(src, state, xs)?;
        return Ok(("JsxAttributes", format!(r#"["properties",{items}]"#)));
    }
    if let full::Kind::JsxAttribute(key, value) = node.kind {
        let name = node_by_id(src, state, key)?;
        let init = match value {
            Some(id) => jsx_value(src, state, id)?,
            None => String::from("null"),
        };
        return Ok((
            "JsxAttribute",
            format!(r#"["name",{name}],["initializer",{init}]"#),
        ));
    }
    if let full::Kind::JsxExpression(marker, child) = node.kind {
        let dots = optional_node(src, state, marker)?;
        let value = optional_node(src, state, child)?;
        return Ok((
            "JsxExpression",
            format!(r#"["dotDotDotToken",{dots}],["expression",{value}]"#),
        ));
    }
    if let full::Kind::JsxOpeningElement(tag, ref types, attrs)
    | full::Kind::JsxSelfClosingElement(tag, ref types, attrs) = node.kind
    {
        let name = node_by_id(src, state, tag)?;
        let types = match types {
            Some(xs) => items_json(src, state, xs)?,
            None => String::from("null"),
        };
        let attrs = node_by_id(src, state, attrs)?;
        let kind = if matches!(node.kind, full::Kind::JsxOpeningElement(..)) {
            "JsxOpeningElement"
        } else {
            "JsxSelfClosingElement"
        };
        return Ok((
            kind,
            format!(r#"["tagName",{name}],["typeArguments",{types}],["attributes",{attrs}]"#),
        ));
    }
    let (full::Kind::JsxElement(first, ref xs, last)
    | full::Kind::JsxFragment(first, ref xs, last)) = node.kind
    else {
        return Err(io::ErrorKind::InvalidData.into());
    };
    let first = node_by_id(src, state, first)?;
    let children = items_json(src, state, xs)?;
    let last = node_by_id(src, state, last)?;
    if matches!(node.kind, full::Kind::JsxElement(..)) {
        Ok((
            "JsxElement",
            format!(
                r#"["openingElement",{first}],["children",{children}],["closingElement",{last}]"#
            ),
        ))
    } else {
        Ok((
            "JsxFragment",
            format!(
                r#"["openingFragment",{first}],["children",{children}],["closingFragment",{last}]"#
            ),
        ))
    }
}

fn jsx_name_fields(
    src: &[u8],
    state: &full::Parser,
    namespace: full::NodeId,
    name: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let ns = identifier_json(src, state, namespace)?;
    let key = identifier_json(src, state, name)?;
    let fields = format!(r#"["namespace",{ns}],["name",{key}]"#);
    Ok(("JsxNamespacedName", fields))
}

fn property_fields(
    src: &[u8],
    state: &full::Parser,
    expression: full::NodeId,
    name: full::NodeId,
    question: &str,
) -> io::Result<String> {
    let left = node_by_id(src, state, expression)?;
    let child = state.node(name).ok_or(io::ErrorKind::InvalidData)?;
    if !matches!(
        child.kind,
        full::Kind::Identifier | full::Kind::PrivateIdentifier
    ) {
        return Err(io::Error::other("expected a property name"));
    }
    let right = node_json(src, state, child)?;
    Ok(format!(
        r#"["expression",{left}],["questionDotToken",{question}],["name",{right}]"#
    ))
}

fn call_target(
    src: &[u8],
    state: &full::Parser,
    head: full::NodeId,
    question: Option<full::NodeId>,
    types: Option<&full::Items>,
) -> io::Result<(String, String)> {
    let node = state.node(head).ok_or(io::ErrorKind::InvalidData)?;
    if let Some(types) = types {
        return Ok((node_json(src, state, node)?, items_json(src, state, types)?));
    }
    if question.is_some() {
        return Ok((node_json(src, state, node)?, String::from("null")));
    }
    if let full::Kind::HeritageBase(base) = node.kind {
        return Ok((node_by_id(src, state, base)?, "null".to_owned()));
    }
    if let full::Kind::ExpressionWithTypeArguments(base, ref types) = node.kind {
        return Ok((
            node_by_id(src, state, base)?,
            items_json(src, state, types)?,
        ));
    }
    Ok((node_json(src, state, node)?, String::from("null")))
}

fn optional_fields(
    src: &[u8],
    state: &full::Parser,
    head: full::NodeId,
    question: Option<full::NodeId>,
    access: &full::Access,
) -> io::Result<(&'static str, String)> {
    let q = optional_node(src, state, question)?;
    match access {
        full::Access::Call(types, values) => {
            let (left, types) = call_target(src, state, head, question, types.as_ref())?;
            let args = items_json(src, state, values)?;
            let fields = format!(
                r#"["expression",{left}],["questionDotToken",{q}],["typeArguments",{types}],["arguments",{args}]"#
            );
            Ok(("CallExpression", fields))
        }
        full::Access::Tagged(types, template) => {
            let (tag, types) = call_target(src, state, head, question, types.as_ref())?;
            let body = node_by_id(src, state, *template)?;
            let fields = format!(
                r#"["tag",{tag}],["questionDotToken",{q}],["typeArguments",{types}],["template",{body}]"#
            );
            Ok(("TaggedTemplateExpression", fields))
        }
        full::Access::Property(name) => {
            let fields = property_fields(src, state, head, *name, &q)?;
            Ok(("PropertyAccessExpression", fields))
        }
        full::Access::Element(index) => {
            let left = node_by_id(src, state, head)?;
            let right = node_by_id(src, state, *index)?;
            let fields = format!(
                r#"["expression",{left}],["questionDotToken",{q}],["argumentExpression",{right}]"#
            );
            Ok(("ElementAccessExpression", fields))
        }
        full::Access::NonNull => expression_fields(src, state, "NonNullExpression", head),
    }
}

fn suffix_json(src: &[u8], state: &full::Parser, item: &full::Suffix) -> io::Result<String> {
    let stop = item.stop;
    let (kind, types, payload) = match &item.action {
        full::Access::Call(types, args) => ("call", types.as_ref(), items_json(src, state, args)?),
        full::Access::Tagged(types, id) => ("tagged", types.as_ref(), node_by_id(src, state, *id)?),
        full::Access::Property(id) => ("property", None, node_by_id(src, state, *id)?),
        full::Access::Element(id) => ("element", None, node_by_id(src, state, *id)?),
        full::Access::NonNull => ("nonNull", None, String::from("null")),
    };
    let types = match types {
        Some(xs) => items_json(src, state, xs)?,
        None => String::from("null"),
    };
    Ok(format!(r#"["{kind}",{types},{payload},{stop}]"#))
}

fn chain_json(src: &[u8], state: &full::Parser, chain: &full::Chain) -> io::Result<String> {
    let question = node_by_id(src, state, chain.question)?;
    let mut steps = suffix_json(src, state, &chain.first)?;
    for item in &chain.rest {
        steps.push(',');
        steps.push_str(&suffix_json(src, state, item)?);
    }
    let stop = chain.stop;
    Ok(format!(
        r#"{{"question":{question},"steps":[{steps}],"stop":{stop}}}"#
    ))
}

fn access_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::PropertyAccessExpression { expression, name } = node.kind {
        let fields = property_fields(src, state, expression, name, "null")?;
        return Ok(("PropertyAccessExpression", fields));
    }
    if let full::Kind::ElementAccessExpression(head, index) = node.kind {
        let left = node_by_id(src, state, head)?;
        let right = node_by_id(src, state, index)?;
        let fields = format!(
            r#"["expression",{left}],["questionDotToken",null],["argumentExpression",{right}]"#
        );
        return Ok(("ElementAccessExpression", fields));
    }
    if let full::Kind::NonNullExpression(head) = node.kind {
        return expression_fields(src, state, "NonNullExpression", head);
    }
    if let full::Kind::HeritageBase(head) = node.kind {
        let left = node_by_id(src, state, head)?;
        return Ok((
            "ExpressionWithTypeArguments",
            format!(r#"["expression",{left}],["typeArguments",null]"#),
        ));
    }
    if let full::Kind::ExpressionWithTypeArguments(head, ref args) = node.kind {
        let left = node_by_id(src, state, head)?;
        let types = items_json(src, state, args)?;
        return Ok((
            "ExpressionWithTypeArguments",
            format!(r#"["expression",{left}],["typeArguments",{types}]"#),
        ));
    }
    if let full::Kind::TaggedTemplateExpression(head, template) = node.kind {
        let (tag, types) = call_target(src, state, head, None, None)?;
        let body = node_by_id(src, state, template)?;
        let fields = format!(
            r#"["tag",{tag}],["questionDotToken",null],["typeArguments",{types}],["template",{body}]"#
        );
        return Ok(("TaggedTemplateExpression", fields));
    }
    if let full::Kind::CallExpression(head, ref args) = node.kind {
        let (left, types) = call_target(src, state, head, None, None)?;
        let values = items_json(src, state, args)?;
        let fields = format!(
            r#"["expression",{left}],["questionDotToken",null],["typeArguments",{types}],["arguments",{values}]"#
        );
        return Ok(("CallExpression", fields));
    }
    if let full::Kind::NewExpression(head, ref args) = node.kind {
        let (left, types) = call_target(src, state, head, None, None)?;
        let values = match args {
            Some(xs) => items_json(src, state, xs)?,
            None => String::from("null"),
        };
        let fields =
            format!(r#"["expression",{left}],["typeArguments",{types}],["arguments",{values}]"#);
        return Ok(("NewExpression", fields));
    }
    Err(io::Error::other("expected a member, call or constructor"))
}

fn closing_fields(src: &[u8], state: &full::Parser, id: full::NodeId) -> io::Result<String> {
    let name = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    let tag = node_json(src, state, name)?;
    Ok(format!(r#"["tagName",{tag}]"#))
}

fn label_fields(src: &[u8], state: &full::Parser, id: Option<full::NodeId>) -> io::Result<String> {
    let label = match id {
        None => String::from("null"),
        Some(id) => identifier_json(src, state, id)?,
    };
    Ok(format!(r#"["label",{label}]"#))
}

fn node_json(src: &[u8], state: &full::Parser, node: &full::Node) -> io::Result<String> {
    node_with_flags(src, state, node, false)
}

fn node_with_flags(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
    ambient: bool,
) -> io::Result<String> {
    let Span { start, stop } = node.span;
    if start > stop || stop > src.len() {
        return Err(io::Error::other("invalid full node span"));
    }
    let mut context = node.context;
    let node_kind = if let full::Kind::LoopDeclarations(id) = node.kind {
        let child = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
        if !matches!(child.kind, full::Kind::VariableDeclarationList(..)) {
            return Err(io::ErrorKind::InvalidData.into());
        }
        &child.kind
    } else if let full::Kind::ModifiedDeclaration(_, id, _) = node.kind {
        let child = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
        context = child.context;
        &child.kind
    } else {
        &node.kind
    };
    let declaration = if let full::Kind::VariableDeclarationList(form, _, missing) = *node_kind {
        Some((form, missing))
    } else {
        None
    };
    context.ambient |= ambient;
    let flags = flags_for(
        context,
        matches!(node.kind, full::Kind::Optional(..)),
        declaration,
        Some(node_kind),
    );
    let (kind, fields) = node_fields(src, state, node)?;
    Ok(format!(
        r#"{{"kind":"{kind}","span":[{start},{stop}],"flags":{flags},"fields":[{fields}]}}"#
    ))
}

fn empty_identifier(pos: usize, context: full::Context) -> String {
    let flags = flags(context, false, None);
    format!(
        r#"{{"kind":"Identifier","span":[{pos},{pos}],"flags":{flags},"fields":[["escapedText",["",""]]]}}"#
    )
}

fn jsdoc_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::JsDocFunctionType(ref xs, result) = node.kind {
        let params = items_json(src, state, xs)?;
        let ty = optional_node(src, state, result)?;
        return Ok((
            "JSDocFunctionType",
            format!(r#"["parameters",{params}],["type",{ty}],["typeArguments",null]"#),
        ));
    }
    let id = full::Node {
        span: node.span,
        context: node.context,
        kind: full::Kind::Identifier,
    };
    let name = node_json(src, state, &id)?;
    Ok((
        "TypeReference",
        format!(r#"["typeName",{name}],["typeArguments",null]"#),
    ))
}

fn missing_type(node: &full::Node) -> io::Result<String> {
    let pos = node.span.start;
    if node.span.stop != pos || !node.context.type_probe {
        return Err(io::Error::other("invalid missing type"));
    }
    let name = empty_identifier(pos, node.context);
    Ok(format!(r#"["typeName",{name}],["typeArguments",null]"#))
}

fn literal_type_fields(
    src: &[u8],
    state: &full::Parser,
    id: full::NodeId,
    span: Span,
) -> io::Result<String> {
    if let Some(full::Kind::PrefixUnaryExpression { operator, operand }) =
        state.node(id).map(|child| &child.kind)
    {
        let value = state.node(*operand).ok_or(io::ErrorKind::InvalidData)?;
        if !matches!(operator, TokenKind::Minus)
            || !matches!(
                value.kind,
                full::Kind::NumericLiteral | full::Kind::BigIntLiteral
            )
        {
            return Err(io::Error::other("invalid negative literal type"));
        }
    }
    let literal = parsed_json(src, state, &full::Parsed { id, span })?;
    Ok(format!(r#"["literal",{literal}]"#))
}

fn bigint_fields(src: &[u8], span: Span) -> io::Result<String> {
    if !matches!(scan_bigint(src, span.start), Ok(Some(n)) if n.stop == span.stop) {
        return Err(io::Error::other("invalid BigInt literal span"));
    }
    let raw = spelling(src, span)?;
    Ok(format!(r#"["text",{raw}]"#))
}

fn static_module_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::ExportAssignment(equals, id) = node.kind {
        let expr = node_by_id(src, state, id)?;
        let marker = if equals { "true" } else { "null" };
        return Ok((
            "ExportAssignment",
            format!(r#"["modifiers",null],["isExportEquals",{marker}],["expression",{expr}]"#),
        ));
    }
    if let full::Kind::ExternalModuleReference(id) = node.kind {
        let expr = node_by_id(src, state, id)?;
        return Ok((
            "ExternalModuleReference",
            format!(r#"["expression",{expr}]"#),
        ));
    }
    if let full::Kind::ImportEqualsDeclaration(id, typed, value) = node.kind {
        let name = node_by_id(src, state, id)?;
        let target = node_by_id(src, state, value)?;
        return Ok((
            "ImportEqualsDeclaration",
            format!(
                r#"["modifiers",null],["name",{name}],["isTypeOnly",{typed}],["moduleReference",{target}]"#
            ),
        ));
    }
    if let full::Kind::ImportDeclaration(c, value, a) = node.kind {
        let clause = optional_node(src, state, c)?;
        let source = node_by_id(src, state, value)?;
        let attrs = optional_node(src, state, a)?;
        return Ok((
            "ImportDeclaration",
            format!(
                r#"["modifiers",null],["importClause",{clause}],["moduleSpecifier",{source}],["assertClause","attributes"],["attributes",{attrs}]"#
            ),
        ));
    }
    if let full::Kind::ExportDeclaration(typed, c, value, a) = node.kind {
        let clause = optional_node(src, state, c)?;
        let source = optional_node(src, state, value)?;
        let attrs = optional_node(src, state, a)?;
        return Ok((
            "ExportDeclaration",
            format!(
                r#"["modifiers",null],["isTypeOnly",{typed}],["exportClause",{clause}],["moduleSpecifier",{source}],["assertClause","attributes"],["attributes",{attrs}]"#
            ),
        ));
    }
    Err(io::Error::other("expected a static module declaration"))
}

fn namespace_declaration(
    src: &[u8],
    state: &full::Parser,
    id: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let value = identifier_json(src, state, id)?;
    Ok((
        "NamespaceExportDeclaration",
        format!(r#"["modifiers",null],["name",{value}]"#),
    ))
}

fn optional_node(src: &[u8], state: &full::Parser, id: Option<full::NodeId>) -> io::Result<String> {
    match id {
        Some(id) => node_by_id(src, state, id),
        None => Ok(String::from("null")),
    }
}

fn import_type_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
    is_type_of: bool,
) -> io::Result<String> {
    let full::Kind::ImportType {
        argument,
        attributes,
        qualifier,
        arguments,
    } = kind
    else {
        return Err(io::Error::other("expected an import type body"));
    };
    let arg = node_by_id(src, state, *argument)?;
    let attrs = optional_node(src, state, *attributes)?;
    let name = optional_node(src, state, *qualifier)?;
    let args = match arguments {
        Some(xs) => items_json(src, state, xs)?,
        None => String::from("null"),
    };
    Ok(format!(
        r#"["argument",{arg}],["attributes",{attrs}],["qualifier",{name}],["typeArguments",{args}],["isTypeOf",{is_type_of}]"#
    ))
}

fn import_node_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::ImportAttribute(key, value) = node.kind {
        let key = node_by_id(src, state, key)?;
        let value = node_by_id(src, state, value)?;
        Ok((
            "ImportAttribute",
            format!(r#"["name",{key}],["value",{value}]"#),
        ))
    } else if let full::Kind::ImportAttributes(assertion, ref xs, multiline) = node.kind {
        let token = crate::name(if assertion {
            TokenKind::KwAssert
        } else {
            TokenKind::KwWith
        });
        let elements = items_json(src, state, xs)?;
        let fields =
            format!(r#"["token","{token}"],["elements",{elements}],["multiLine",{multiline}]"#);
        Ok(("ImportAttributes", fields))
    } else if let full::Kind::TypeOfImport(id) = node.kind {
        let body = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
        Ok((
            "ImportType",
            import_type_fields(src, state, &body.kind, true)?,
        ))
    } else {
        Ok((
            "ImportType",
            import_type_fields(src, state, &node.kind, false)?,
        ))
    }
}

fn type_list_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (label, field, xs) = if let full::Kind::TypeLiteral(xs) = kind {
        ("TypeLiteral", "members", xs)
    } else if let full::Kind::IntersectionType(xs) = kind {
        ("IntersectionType", "types", xs)
    } else if let full::Kind::UnionType(xs) = kind {
        ("UnionType", "types", xs)
    } else {
        return Err(io::Error::other("expected a list of types or members"));
    };
    let values = items_json(src, state, xs)?;
    Ok((label, format!(r#"["{field}",{values}]"#)))
}

fn throw_fields(src: &[u8], state: &full::Parser, id: full::NodeId) -> io::Result<String> {
    let child = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    let value =
        if child.span.start == child.span.stop && matches!(child.kind, full::Kind::Identifier) {
            empty_identifier(child.span.start, child.context)
        } else {
            node_json(src, state, child)?
        };
    Ok(format!(r#"["expression",{value}]"#))
}

fn if_fields(
    src: &[u8],
    state: &full::Parser,
    test: full::NodeId,
    yes: full::NodeId,
    no: Option<full::NodeId>,
) -> io::Result<String> {
    let test = node_by_id(src, state, test)?;
    let yes = node_by_id(src, state, yes)?;
    let no = optional_node(src, state, no)?;
    Ok(format!(
        r#"["expression",{test}],["thenStatement",{yes}],["elseStatement",{no}]"#
    ))
}

fn expression_fields(
    src: &[u8],
    state: &full::Parser,
    name: &'static str,
    id: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let value = node_by_id(src, state, id)?;
    Ok((name, format!(r#"["expression",{value}]"#)))
}

fn collection_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let (name, field, items, multi_line) = if let ArrayLiteralExpression(ref xs, flag) = node.kind {
        ("ArrayLiteralExpression", "elements", xs, flag)
    } else if let full::Kind::Block(ref xs, flag) = node.kind {
        ("Block", "statements", xs, flag)
    } else if let ObjectLiteralExpression(ref xs, flag) = node.kind {
        ("ObjectLiteralExpression", "properties", xs, flag)
    } else {
        return Err(io::Error::other("expected a collection literal"));
    };
    let values = items_json(src, state, items)?;
    let fields = format!(r#"["{field}",{values}],["multiLine",{multi_line}]"#);
    Ok((name, fields))
}

fn binary_fields(
    src: &[u8],
    state: &full::Parser,
    left: full::NodeId,
    operator: full::NodeId,
    right: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let left = node_by_id(src, state, left)?;
    let op = node_by_id(src, state, operator)?;
    let right = node_by_id(src, state, right)?;
    let fields = format!(r#"["left",{left}],["operatorToken",{op}],["right",{right}]"#);
    Ok(("BinaryExpression", fields))
}

fn singleton(
    src: &[u8],
    state: &full::Parser,
    id: full::NodeId,
    start: usize,
) -> io::Result<String> {
    let stop = state.node(id).ok_or(io::ErrorKind::InvalidData)?.span.stop;
    let items = full::Items {
        span: Span { start, stop },
        values: vec![id],
        trailing_comma: false,
    };
    items_json(src, state, &items)
}

fn signature_fields(
    src: &[u8],
    state: &full::Parser,
    types: Option<&full::Items>,
    parameters: &full::Items,
    result: Option<full::NodeId>,
) -> io::Result<String> {
    let types = match types {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let params = items_json(src, state, parameters)?;
    let ty = optional_node(src, state, result)?;
    Ok(format!(
        r#"["typeParameters",{types}],["parameters",{params}],["type",{ty}],["typeArguments",null]"#
    ))
}

fn object_token(label: &str, span: Option<Span>, ctx: full::Context) -> String {
    match span {
        Some(s) => function_token(label, s, ctx),
        None => "null".to_owned(),
    }
}

fn object_items(
    src: &[u8],
    state: &full::Parser,
    items: Option<&full::Items>,
) -> io::Result<String> {
    match items {
        Some(ms) => items_json(src, state, ms),
        None => Ok("null".to_owned()),
    }
}

fn object_tail(src: &[u8], state: &full::Parser, tail: &full::ObjectBody) -> io::Result<String> {
    let types = object_items(src, state, tail.types.as_ref())?;
    let parameters = items_json(src, state, &tail.parameters)?;
    let ty = optional_node(src, state, tail.result)?;
    let body = optional_node(src, state, tail.body)?;
    Ok(format!(
        r#"["typeParameters",{types}],["parameters",{parameters}],["type",{ty}],["body",{body}],["typeArguments",null]"#
    ))
}

fn class_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let (inner, items) = if let full::Kind::ModifiedClassMember(mods, id) = &node.kind {
        let child = state.node(*id).ok_or(io::ErrorKind::InvalidData)?;
        (child, Some(mods))
    } else {
        (node, None)
    };
    if let full::Kind::IndexSignature(ps, result) = &inner.kind {
        return index_fields(src, state, items, ps, *result);
    }
    let named = matches!(
        inner.kind,
        full::Kind::PropertyDeclaration { .. } | full::Kind::MethodDeclaration(..)
    );
    let mods = if let Some(items) = items {
        let declared = named
            && items.values.iter().any(|id| {
                state
                    .node(*id)
                    .is_some_and(|n| matches!(n.kind, full::Kind::Modifier(TokenKind::KwDeclare)))
            });
        items_with_flags(src, state, items, declared)?
    } else {
        "null".to_owned()
    };
    let (label, tail) = if let full::Kind::ClassStaticBlockDeclaration(body) = &inner.kind {
        let body = node_by_id(src, state, *body)?;
        ("ClassStaticBlockDeclaration", format!(r#"["body",{body}]"#))
    } else if let full::Kind::Constructor(tail) = &inner.kind {
        ("Constructor", object_tail(src, state, tail)?)
    } else if let full::Kind::PropertyDeclaration {
        name,
        question,
        bang,
        ty,
        init,
    } = &inner.kind
    {
        let name = node_by_id(src, state, *name)?;
        let q = object_token("QuestionToken", *question, inner.context);
        let b = optional_node(src, state, *bang)?;
        let ty = optional_node(src, state, *ty)?;
        let value = optional_node(src, state, *init)?;
        let fields = format!(
            r#"["name",{name}],["questionToken",{q}],["exclamationToken",{b}],["type",{ty}],["initializer",{value}]"#
        );
        ("PropertyDeclaration", fields)
    } else if matches!(
        inner.kind,
        full::Kind::ValueGetter(..)
            | full::Kind::ValueSetter(..)
            | full::Kind::MethodDeclaration(..)
    ) {
        return object_fields(src, state, inner, Some(mods));
    } else {
        return Err(io::Error::other("expected a class element"));
    };
    Ok((label, format!(r#"["modifiers",{mods}],{tail}"#)))
}

fn object_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
    outer: Option<String>,
) -> io::Result<(&'static str, String)> {
    let ctx = node.context;
    if let full::Kind::ValueGetter(ms, key, body) | full::Kind::ValueSetter(ms, key, body) =
        &node.kind
    {
        let label = if matches!(node.kind, full::Kind::ValueGetter(..)) {
            "GetAccessor"
        } else {
            "SetAccessor"
        };
        let mods = match outer {
            Some(mods) => mods,
            None => object_items(src, state, ms.as_ref())?,
        };
        let name = node_by_id(src, state, *key)?;
        let tail = object_tail(src, state, body)?;
        return Ok((
            label,
            format!(r#"["modifiers",{mods}],["name",{name}],{tail}"#),
        ));
    }
    let (label, mods, star, field, tail) =
        if let full::Kind::MethodDeclaration(ms, star, key, body) = &node.kind {
            let asterisk = object_token("AsteriskToken", *star, ctx);
            let star = format!(r#",["asteriskToken",{asterisk}]"#);
            (
                "MethodDeclaration",
                ms,
                star,
                key,
                object_tail(src, state, body)?,
            )
        } else if let full::Kind::PropertyAssignment(ms, key, id) = &node.kind {
            let value = node_by_id(src, state, *id)?;
            let tail = format!(r#"["initializer",{value}]"#);
            ("PropertyAssignment", ms, String::new(), key, tail)
        } else if let full::Kind::ShorthandPropertyAssignment(ms, key, equal, id) = &node.kind {
            let equals = object_token("EqualsToken", *equal, ctx);
            let value = optional_node(src, state, *id)?;
            let tail =
                format!(r#"["equalsToken",{equals}],["objectAssignmentInitializer",{value}]"#);
            ("ShorthandPropertyAssignment", ms, String::new(), key, tail)
        } else {
            return Err(io::Error::other("expected an object property"));
        };
    let mods = match outer {
        Some(mods) => mods,
        None => object_items(src, state, mods.as_ref())?,
    };
    let name = node_by_id(src, state, field.name)?;
    let q = object_token("QuestionToken", field.question, ctx);
    let b = object_token("ExclamationToken", field.bang, ctx);
    let fields = format!(
        r#"["modifiers",{mods}]{star},["name",{name}],["questionToken",{q}],["exclamationToken",{b}],{tail}"#
    );
    Ok((label, fields))
}

fn accessor_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
    modifiers: Option<&full::Items>,
) -> io::Result<(&'static str, String)> {
    let (label, key, types, ps, ty, body) = if let full::Kind::GetAccessor(k, ts, ps, ty, b) = kind
    {
        ("GetAccessor", k, ts, ps, ty, b)
    } else {
        let full::Kind::SetAccessor(k, ts, ps, ty, b) = kind else {
            return Err(io::Error::other("expected an accessor"));
        };
        ("SetAccessor", k, ts, ps, ty, b)
    };
    let mods = match modifiers {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let name = node_by_id(src, state, *key)?;
    let types = match types {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let params = items_json(src, state, ps)?;
    let result = optional_node(src, state, *ty)?;
    let body = optional_node(src, state, *body)?;
    let fields = format!(
        r#"["modifiers",{mods}],["name",{name}],["typeParameters",{types}],["parameters",{params}],["type",{result}],["body",{body}],["typeArguments",null]"#
    );
    Ok((label, fields))
}

fn declaration_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::TypeAliasDeclaration(id, types, body) = kind {
        return alias_fields(src, state, *id, types.as_ref(), *body);
    }
    if let full::Kind::HeritageClause(is_extends, items) = kind {
        let token = crate::name(if *is_extends {
            TokenKind::KwExtends
        } else {
            TokenKind::KwImplements
        });
        let types = items_json(src, state, items)?;
        return Ok((
            "HeritageClause",
            format!(r#"["token","{token}"],["types",{types}]"#),
        ));
    }
    if matches!(kind, full::Kind::InterfaceDeclaration(..)) {
        return interface_fields(src, state, kind);
    }
    enum_fields(src, state, kind)
}

fn alias_fields(
    src: &[u8],
    state: &full::Parser,
    ident: full::NodeId,
    types: Option<&full::Items>,
    body: full::NodeId,
) -> io::Result<(&'static str, String)> {
    let name = node_by_id(src, state, ident)?;
    let types = match types {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let ty = node_by_id(src, state, body)?;
    let fields =
        format!(r#"["modifiers",null],["name",{name}],["typeParameters",{types}],["type",{ty}]"#);
    Ok(("TypeAliasDeclaration", fields))
}

fn class_definition_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (label, mods, id, params, clauses, body) =
        if let full::Kind::ClassDeclaration(id, ts, cs, ms) = kind {
            ("ClassDeclaration", None, id, ts, cs, ms)
        } else if let full::Kind::ClassExpression(front, id, ts, cs, ms) = kind {
            ("ClassExpression", front.as_ref(), id, ts, cs, ms)
        } else {
            return Err(io::Error::other("expected a class definition"));
        };
    let modifiers = object_items(src, state, mods)?;
    let name = optional_node(src, state, *id)?;
    let types = object_items(src, state, params.as_ref())?;
    let bases = object_items(src, state, clauses.as_ref())?;
    let members = items_json(src, state, body)?;
    let fields = format!(
        r#"["modifiers",{modifiers}],["name",{name}],["typeParameters",{types}],["heritageClauses",{bases}],["members",{members}]"#
    );
    Ok((label, fields))
}

fn interface_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let full::Kind::InterfaceDeclaration(id, params, clauses, body) = kind else {
        return Err(io::Error::other("expected an interface"));
    };
    let name = node_by_id(src, state, *id)?;
    let types = match params {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let bases = match clauses {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let members = items_json(src, state, body)?;
    let fields = format!(
        r#"["modifiers",null],["name",{name}],["typeParameters",{types}],["heritageClauses",{bases}],["members",{members}]"#
    );
    Ok(("InterfaceDeclaration", fields))
}

fn callable_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let (modifier, types, ps, result) = if let full::Kind::FunctionType {
        ref type_parameters,
        ref parameters,
        result,
    } = *kind
    {
        (None, type_parameters, parameters, result)
    } else {
        let full::Kind::ConstructorType {
            pos,
            modifier,
            ref type_parameters,
            ref parameters,
            result,
        } = *kind
        else {
            return Err(io::Error::other("expected a callable type"));
        };
        let mods = match modifier {
            Some(id) => singleton(src, state, id, pos)?,
            None => "null".to_owned(),
        };
        (Some(mods), type_parameters, parameters, result)
    };
    let types = match types {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let params = items_json(src, state, ps)?;
    let ty = node_by_id(src, state, result)?;
    let tail = format!(r#"["typeParameters",{types}],["parameters",{params}],["type",{ty}]"#);
    if let Some(mods) = modifier {
        let fields = format!(r#"["modifiers",{mods}],{tail},["typeArguments",null]"#);
        Ok(("ConstructorType", fields))
    } else {
        let fields = format!(r#"{tail},["modifiers",null],["typeArguments",null]"#);
        Ok(("FunctionType", fields))
    }
}

fn function_token(kind: &str, span: Span, ctx: full::Context) -> String {
    let flags = flags(ctx, false, None);
    let Span { start, stop } = span;
    format!(r#"{{"kind":"{kind}","span":[{start},{stop}],"flags":{flags},"fields":[]}}"#)
}

fn function_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let mut ctx = node.context;
    let (label, mods, fields, body) =
        if let full::Kind::FunctionDeclaration(fields, body) = &node.kind {
            ("FunctionDeclaration", "null".to_owned(), fields, *body)
        } else if let full::Kind::FunctionExpression(pos, modifier, fields, body) = &node.kind {
            ctx.decorator = false;
            let mods = if let Some(span) = modifier {
                let stop = span.stop;
                let kw = function_token("AsyncKeyword", *span, ctx);
                format!(r#"{{"span":[{pos},{stop}],"values":[{kw}],"trailingComma":false}}"#)
            } else {
                "null".to_owned()
            };
            ("FunctionExpression", mods, fields, Some(*body))
        } else {
            return Err(io::Error::other("expected a function"));
        };
    let star = match fields.star {
        Some(span) => function_token("AsteriskToken", span, ctx),
        None => "null".to_owned(),
    };
    let name = optional_node(src, state, fields.name)?;
    let types = match &fields.types {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let params = items_json(src, state, &fields.parameters)?;
    let result = optional_node(src, state, fields.result)?;
    let body = optional_node(src, state, body)?;
    let fields = format!(
        r#"["modifiers",{mods}],["asteriskToken",{star}],["name",{name}],["typeParameters",{types}],["parameters",{params}],["type",{result}],["body",{body}],["typeArguments",null]"#
    );
    Ok((label, fields))
}

fn arrow_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let modifiers = |pos, modifier| match modifier {
        Some(kw) => singleton(src, state, kw, pos),
        None => Ok("null".to_owned()),
    };
    let (mods, types, params, result, marker, body) = if let full::Kind::SimpleArrow {
        pos,
        modifier,
        parameter_start,
        parameter,
        marker,
        body,
    } = *kind
    {
        (
            modifiers(pos, modifier)?,
            None,
            singleton(src, state, parameter, parameter_start)?,
            None,
            marker,
            body,
        )
    } else {
        let full::Kind::ParenArrow {
            pos,
            modifier,
            ref type_parameters,
            ref parameters,
            result,
            marker,
            body,
        } = *kind
        else {
            return Err(io::Error::other("expected an arrow"));
        };
        (
            modifiers(pos, modifier)?,
            type_parameters.as_ref(),
            items_json(src, state, parameters)?,
            result,
            marker,
            body,
        )
    };
    let types = match types {
        Some(xs) => items_json(src, state, xs)?,
        None => "null".to_owned(),
    };
    let ty = optional_node(src, state, result)?;
    let arrow = node_by_id(src, state, marker)?;
    let body = node_by_id(src, state, body)?;
    let fields = format!(
        r#"["modifiers",{mods}],["typeParameters",{types}],["parameters",{params}],["type",{ty}],["equalsGreaterThanToken",{arrow}],["body",{body}],["typeArguments",null]"#
    );
    Ok(("ArrowFunction", fields))
}

fn conditional_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::ConditionalType(check, bound, yes, no) = *kind {
        let check = node_by_id(src, state, check)?;
        let bound = node_by_id(src, state, bound)?;
        let yes = node_by_id(src, state, yes)?;
        let no = node_by_id(src, state, no)?;
        let fields = format!(
            r#"["checkType",{check}],["extendsType",{bound}],["trueType",{yes}],["falseType",{no}]"#
        );
        return Ok(("ConditionalType", fields));
    }
    let full::Kind::ConditionalExpression(test, question, yes, colon, no) = *kind else {
        return Err(io::Error::other("expected a conditional expression"));
    };
    let test = node_by_id(src, state, test)?;
    let question = node_by_id(src, state, question)?;
    let yes = node_by_id(src, state, yes)?;
    let colon = node_by_id(src, state, colon)?;
    let no = node_by_id(src, state, no)?;
    let fields = format!(
        r#"["condition",{test}],["questionToken",{question}],["whenTrue",{yes}],["colonToken",{colon}],["whenFalse",{no}],["flowNodeWhenFalse",null],["flowNodeWhenTrue",null]"#
    );
    Ok(("ConditionalExpression", fields))
}

fn variable_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::VariableDeclarationList(_, items, _) = kind {
        let declarations = items_json(src, state, items)?;
        return Ok((
            "VariableDeclarationList",
            format!(r#"["declarations",{declarations}]"#),
        ));
    }
    if let full::Kind::VariableStatement(id) = *kind {
        let list = node_by_id(src, state, id)?;
        return Ok((
            "VariableStatement",
            format!(r#"["modifiers",null],["declarationList",{list}]"#),
        ));
    }
    let full::Kind::VariableDeclaration {
        name,
        bang,
        ty,
        init,
    } = *kind
    else {
        return Err(io::Error::other("expected variable declaration"));
    };
    let name = node_by_id(src, state, name)?;
    let bang = optional_node(src, state, bang)?;
    let ty = optional_node(src, state, ty)?;
    let init = optional_node(src, state, init)?;
    let fields = format!(
        r#"["name",{name}],["exclamationToken",{bang}],["type",{ty}],["initializer",{init}]"#
    );
    Ok(("VariableDeclaration", fields))
}

fn binding_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    let full::Kind::BindingElement {
        dot_dot_dot_token,
        property_name,
        name,
        initializer,
    } = *kind
    else {
        return Err(io::Error::other("expected a binding element"));
    };
    let dots = optional_node(src, state, dot_dot_dot_token)?;
    let key = optional_node(src, state, property_name)?;
    let name = node_by_id(src, state, name)?;
    let value = optional_node(src, state, initializer)?;
    let fields = format!(
        r#"["dotDotDotToken",{dots}],["propertyName",{key}],["name",{name}],["initializer",{value}]"#
    );
    Ok(("BindingElement", fields))
}

fn yield_fields(
    src: &[u8],
    state: &full::Parser,
    star: Option<full::NodeId>,
    operand: Option<full::NodeId>,
) -> io::Result<(&'static str, String)> {
    let operator = optional_node(src, state, star)?;
    let value = optional_node(src, state, operand)?;
    let fields = format!(r#"["asteriskToken",{operator}],["expression",{value}]"#);
    Ok(("YieldExpression", fields))
}

fn elements_fields(
    src: &[u8],
    state: &full::Parser,
    name: &'static str,
    items: &full::Items,
) -> io::Result<(&'static str, String)> {
    let elements = items_json(src, state, items)?;
    Ok((name, format!(r#"["elements",{elements}]"#)))
}

fn literal_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let value = if matches!(node.kind, full::Kind::NumericLiteral) {
        ("NumericLiteral", numeric_fields(src, node.span)?)
    } else if matches!(node.kind, full::Kind::BigIntLiteral) {
        ("BigIntLiteral", bigint_fields(src, node.span)?)
    } else if let full::Kind::StringLiteral {
        extended_unicode_escape,
    } = node.kind
    {
        (
            "StringLiteral",
            string_fields(src, node.span, extended_unicode_escape)?,
        )
    } else if let full::Kind::LiteralType(id) = node.kind {
        (
            "LiteralType",
            literal_type_fields(src, state, id, node.span)?,
        )
    } else if matches!(node.kind, full::Kind::RegularExpressionLiteral) {
        let raw = spelling(src, node.span)?;
        ("RegularExpressionLiteral", format!(r#"["text",{raw}]"#))
    } else {
        return template_fields(src, state, node);
    };
    Ok(value)
}

macro_rules! project_node {
    ($src:ident, $state:ident, $node:ident, $($arms:tt)*) => {
        project_node!(@fields $src, $state, $node, [
            ThisKeyword, ThisType, IntrinsicKeyword, AsyncKeyword, AssertsKeyword, SuperKeyword,
            NullKeyword, TrueKeyword, FalseKeyword, ImportKeyword,
            DebuggerStatement, EqualsGreaterThanToken, OmittedExpression, EmptyStatement,
            SemicolonClassElement, DotDotDotToken, ExclamationToken, ReadonlyKeyword,
            QuestionToken, QuestionDotToken, ColonToken, PlusToken, MinusToken,
            JsxOpeningFragment, JsxClosingFragment,
        ], [
            Decorator, ComputedPropertyName, ParenthesizedExpression,
            SpreadElement, SpreadAssignment, JsxSpreadAttribute, AwaitExpression, DeleteExpression,
            TypeOfExpression, VoidExpression,
        ], [ArrayBindingPattern, TupleType, ObjectBindingPattern, NamedImports, NamedExports],
        $($arms)*)
    };
    (@fields $src:ident, $state:ident, $node:ident, [$($leaf:ident),* $(,)?],
        [$($expr:ident),* $(,)?], [$($list:ident),* $(,)?], $($arms:tt)*) => {
        match $node.kind {
            $(full::Kind::$leaf => Ok((stringify!($leaf), String::new())),)*
            $(full::Kind::$expr(id) => expression_fields($src, $state, stringify!($expr), id),)*
            $(full::Kind::$list(ref xs) => elements_fields($src, $state, stringify!($list), xs),)*
            full::Kind::JsxText(_) | full::Kind::JsxAttributes(_) | full::Kind::JsxAttribute(..)
            | full::Kind::JsxExpression(..) | full::Kind::JsxOpeningElement(..)
            | full::Kind::JsxSelfClosingElement(..) | full::Kind::JsxElement(..)
            | full::Kind::JsxFragment(..) => jsx_fields($src, $state, $node),
            full::Kind::ModuleDeclaration { .. } => module_fields($src, $state, $node),
            full::Kind::ModuleBlock(ref items) => {
                let statements = items_json($src, $state, items)?;
                Ok(("ModuleBlock", format!(r#"["statements",{statements}]"#)))
            }
            full::Kind::ModifiedDeclaration(ref mods, id, ambient) =>
                modified_declaration($src, $state, mods, id, ambient),
            full::Kind::ExportAssignment(..) | full::Kind::ExternalModuleReference(..)
            | full::Kind::ImportEqualsDeclaration(..) | full::Kind::ImportDeclaration(..)
            | full::Kind::ExportDeclaration(..) => static_module_fields($src, $state, $node),
            full::Kind::NamespaceExportDeclaration(id) => namespace_declaration($src, $state, id),
            $($arms)*
        }
    };
}

fn module_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    let full::Kind::ModuleDeclaration { name, body, .. } = node.kind else {
        return Err(io::Error::other("expected module declaration"));
    };
    let id = node_by_id(src, state, name)?;
    let block = optional_node(src, state, body)?;
    let fields = format!(r#"["modifiers",null],["name",{id}],["body",{block}]"#);
    Ok(("ModuleDeclaration", fields))
}

fn enum_fields(
    src: &[u8],
    state: &full::Parser,
    kind: &full::Kind,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::EnumDeclaration(id, ref members) = *kind {
        let name = node_by_id(src, state, id)?;
        let members = items_json(src, state, members)?;
        let fields = format!(r#"["modifiers",null],["name",{name}],["members",{members}]"#);
        Ok(("EnumDeclaration", fields))
    } else {
        let full::Kind::EnumMember(id, init) = *kind else {
            return Err(io::Error::other("expected enum member"));
        };
        let name = node_by_id(src, state, id)?;
        let init = optional_node(src, state, init)?;
        Ok((
            "EnumMember",
            format!(r#"["name",{name}],["initializer",{init}]"#),
        ))
    }
}

fn predicate_fields(
    src: &[u8],
    state: &full::Parser,
    modifier: Option<full::NodeId>,
    subject: full::NodeId,
    ty: Option<full::NodeId>,
) -> io::Result<(&'static str, String)> {
    let kw = optional_node(src, state, modifier)?;
    let name = node_by_id(src, state, subject)?;
    let ty = optional_node(src, state, ty)?;
    let fields = format!(r#"["assertsModifier",{kw}],["parameterName",{name}],["type",{ty}]"#);
    Ok(("TypePredicate", fields))
}

fn iteration_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::WhileStatement(test, body) = node.kind {
        let expr = node_by_id(src, state, test)?;
        let stmt = node_by_id(src, state, body)?;
        return Ok((
            "WhileStatement",
            format!(r#"["expression",{expr}],["statement",{stmt}]"#),
        ));
    }
    if let full::Kind::DoStatement(body, test) = node.kind {
        let expr = node_by_id(src, state, test)?;
        let stmt = node_by_id(src, state, body)?;
        return Ok((
            "DoStatement",
            format!(r#"["statement",{stmt}],["expression",{expr}]"#),
        ));
    }
    if let full::Kind::ForStatement(init, test, step, body) = node.kind {
        let first = optional_node(src, state, init)?;
        let condition = optional_node(src, state, test)?;
        let update = optional_node(src, state, step)?;
        let stmt = node_by_id(src, state, body)?;
        return Ok((
            "ForStatement",
            format!(
                r#"["initializer",{first}],["condition",{condition}],["incrementor",{update}],["statement",{stmt}]"#
            ),
        ));
    }
    if let full::Kind::ForInStatement(init, rhs, body) = node.kind {
        let first = node_by_id(src, state, init)?;
        let expr = node_by_id(src, state, rhs)?;
        let stmt = node_by_id(src, state, body)?;
        return Ok((
            "ForInStatement",
            format!(r#"["initializer",{first}],["expression",{expr}],["statement",{stmt}]"#),
        ));
    }
    if let full::Kind::ForOfStatement(modifier, init, rhs, body) = node.kind {
        let aw = if let Some(Span { start, stop }) = modifier {
            let info = flags(node.context, false, None);
            format!(
                r#"{{"kind":"AwaitKeyword","span":[{start},{stop}],"flags":{info},"fields":[]}}"#
            )
        } else {
            "null".to_owned()
        };
        let first = node_by_id(src, state, init)?;
        let expr = node_by_id(src, state, rhs)?;
        let stmt = node_by_id(src, state, body)?;
        return Ok((
            "ForOfStatement",
            format!(
                r#"["awaitModifier",{aw}],["initializer",{first}],["expression",{expr}],["statement",{stmt}]"#
            ),
        ));
    }
    Err(io::ErrorKind::InvalidData.into())
}

fn control_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    if let full::Kind::SwitchStatement(test, body) = node.kind {
        let test = node_by_id(src, state, test)?;
        let body = node_by_id(src, state, body)?;
        return Ok((
            "SwitchStatement",
            format!(r#"["expression",{test}],["caseBlock",{body}],["possiblyExhaustive",false]"#),
        ));
    }
    if let full::Kind::CaseBlock(ref xs) = node.kind {
        let clauses = items_json(src, state, xs)?;
        return Ok(("CaseBlock", format!(r#"["clauses",{clauses}]"#)));
    }
    if let full::Kind::CaseClause(test, ref xs) = node.kind {
        let test = node_by_id(src, state, test)?;
        let statements = items_json(src, state, xs)?;
        return Ok((
            "CaseClause",
            format!(r#"["expression",{test}],["statements",{statements}]"#),
        ));
    }
    if let full::Kind::DefaultClause(ref xs) = node.kind {
        let statements = items_json(src, state, xs)?;
        return Ok(("DefaultClause", format!(r#"["statements",{statements}]"#)));
    }
    if let full::Kind::TryStatement(body, caught, last) = node.kind {
        let body = node_by_id(src, state, body)?;
        let caught = optional_node(src, state, caught)?;
        let last = optional_node(src, state, last)?;
        return Ok((
            "TryStatement",
            format!(r#"["tryBlock",{body}],["catchClause",{caught}],["finallyBlock",{last}]"#),
        ));
    }
    if let full::Kind::CatchClause(decl, body) = node.kind {
        let decl = optional_node(src, state, decl)?;
        let body = node_by_id(src, state, body)?;
        return Ok((
            "CatchClause",
            format!(r#"["variableDeclaration",{decl}],["block",{body}]"#),
        ));
    }
    Err(io::ErrorKind::InvalidData.into())
}

fn statement_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    use full::Kind as K;
    if let K::ReturnStatement(id) = node.kind {
        let value = optional_node(src, state, id)?;
        return Ok(("ReturnStatement", format!(r#"["expression",{value}]"#)));
    }
    if let K::ThrowStatement(id) = node.kind {
        return Ok(("ThrowStatement", throw_fields(src, state, id)?));
    }
    if let K::ExpressionStatement(id) = node.kind {
        return expression_fields(src, state, "ExpressionStatement", id);
    }
    if let K::IfStatement(test, yes, no) = node.kind {
        return Ok(("IfStatement", if_fields(src, state, test, yes, no)?));
    }
    if let K::WithStatement(test, body) = node.kind {
        let expression = node_by_id(src, state, test)?;
        let child = node_by_id(src, state, body)?;
        return Ok((
            "WithStatement",
            format!(r#"["expression",{expression}],["statement",{child}]"#),
        ));
    }
    if let K::LabeledStatement(id, body) = node.kind {
        let label = node_by_id(src, state, id)?;
        let child = node_by_id(src, state, body)?;
        return Ok((
            "LabeledStatement",
            format!(r#"["label",{label}],["statement",{child}]"#),
        ));
    }
    if let K::BreakStatement(id) = node.kind {
        return Ok(("BreakStatement", label_fields(src, state, id)?));
    }
    if let K::ContinueStatement(id) = node.kind {
        return Ok(("ContinueStatement", label_fields(src, state, id)?));
    }
    if matches!(
        node.kind,
        K::WhileStatement(..)
            | K::DoStatement(..)
            | K::ForStatement(..)
            | K::ForInStatement(..)
            | K::ForOfStatement(..)
    ) {
        return iteration_fields(src, state, node);
    }
    control_fields(src, state, node)
}

fn modified_declaration(
    src: &[u8],
    state: &full::Parser,
    mods: &full::Items,
    id: full::NodeId,
    ambient: bool,
) -> io::Result<(&'static str, String)> {
    let child = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
    let modifiers = items_with_flags(src, state, mods, ambient)?;
    let (kind, fields) = node_fields(src, state, child)?;
    let tail = fields
        .strip_prefix(r#"["modifiers",null],"#)
        .ok_or(io::ErrorKind::InvalidData)?;
    Ok((kind, format!(r#"["modifiers",{modifiers}],{tail}"#)))
}

fn node_fields(
    src: &[u8],
    state: &full::Parser,
    node: &full::Node,
) -> io::Result<(&'static str, String)> {
    project_node!(src, state, node,
        full::Kind::Identifier => Ok(("Identifier", escaped_text(src, node.span)?)),
        full::Kind::PrivateIdentifier => Ok(("PrivateIdentifier", escaped_text(src, node.span)?)),
        full::Kind::MissingTypeReference => Ok(("TypeReference", missing_type(node)?)),
        full::Kind::JsDocFunctionReference | full::Kind::JsDocFunctionType(..) => jsdoc_fields(src, state, node),
        full::Kind::TypeReference(i, ref xs) => named_type_fields(src, state, i, xs.as_ref(), false),
        full::Kind::TypeQuery(i, ref xs) => named_type_fields(src, state, i, xs.as_ref(), true),
        full::Kind::ImportAttribute(..) | full::Kind::ImportAttributes(..)
        | full::Kind::ImportType { .. }
        | full::Kind::TypeOfImport(_) => import_node_fields(src, state, node),
        full::Kind::MappedType { .. } => mapped_fields(src, state, node),
        full::Kind::TypePredicate { modifier, subject, ty } => predicate_fields(src, state, modifier, subject, ty),
        full::Kind::KeywordType(k) => Ok((keyword_kind(k)?, String::new())),
        full::Kind::TypeOperator(op, id) => type_operator_fields(src, state, op, id),
        full::Kind::Modifier(k) => Ok((modifier_kind(k)?, String::new())),
        full::Kind::ReturnStatement(..) | full::Kind::ThrowStatement(..) | full::Kind::ExpressionStatement(..)
        | full::Kind::IfStatement(..) | full::Kind::WithStatement(..) | full::Kind::LabeledStatement(..)
        | full::Kind::WhileStatement(..) | full::Kind::DoStatement(..) | full::Kind::ForStatement(..)
        | full::Kind::ForInStatement(..) | full::Kind::ForOfStatement(..) | full::Kind::SwitchStatement(..)
        | full::Kind::CaseBlock(..) | full::Kind::CaseClause(..) | full::Kind::DefaultClause(..) | full::Kind::TryStatement(..)
        | full::Kind::CatchClause(..) | full::Kind::BreakStatement(..) | full::Kind::ContinueStatement(..)
            => statement_fields(src, state, node),
        full::Kind::YieldExpression(star, child) => yield_fields(src, state, star, child),
        BinaryExpression(left, op, right) => binary_fields(src, state, left, op, right),
        full::Kind::ConditionalExpression(..) | full::Kind::ConditionalType(..) => conditional_fields(src, state, &node.kind),
        full::Kind::ModifiedTypeMember(..) | full::Kind::IndexSignature(..)
        | full::Kind::MethodSignature(..) | full::Kind::PropertySignature(..)
        | full::Kind::GetAccessor(..) | full::Kind::SetAccessor(..) => member_fields(src, state, &node.kind),
        full::Kind::CallSignature(..) | full::Kind::ConstructSignature(..) => anonymous_signature_fields(src, state, &node.kind),
        full::Kind::ClassDeclaration(..) | full::Kind::ClassExpression(..) => {
            class_definition_fields(src, state, &node.kind)
        }
        full::Kind::TypeAliasDeclaration(..) | full::Kind::InterfaceDeclaration(..)
        | full::Kind::EnumDeclaration(..) | full::Kind::EnumMember(..)
        | full::Kind::HeritageClause(..) => declaration_fields(src, state, &node.kind),
        full::Kind::PropertyAssignment(..)
        | full::Kind::ShorthandPropertyAssignment(..)
        | full::Kind::ValueGetter(..)
        | full::Kind::ValueSetter(..)
        | full::Kind::MethodDeclaration(..) => object_fields(src, state, node, None),
        full::Kind::ClassStaticBlockDeclaration(..) | full::Kind::Constructor(..)
        | full::Kind::PropertyDeclaration { .. } | full::Kind::ModifiedClassMember(..) => {
            class_fields(src, state, node)
        }
        full::Kind::FunctionDeclaration(..) | full::Kind::FunctionExpression(..) => {
            function_fields(src, state, node)
        }
        FunctionType { .. } | ConstructorType { .. } => callable_fields(src, state, &node.kind),
        SimpleArrow { .. } | ParenArrow { .. } => arrow_fields(src, state, &node.kind),
        full::Kind::ParenthesizedType(_) | full::Kind::OptionalType(_)
        | full::Kind::JsDocVariadicType(_) | full::Kind::JsDocOptionalType(_)
        | full::Kind::RestType(_) | full::Kind::NamedTupleMember { .. } => tuple_type_fields(src, state, &node.kind),
        full::Kind::PrefixUnaryExpression { .. } | full::Kind::PostfixUnaryExpression { .. } => unary_fields(src, state, node),
        full::Kind::AsExpression(..)
        | full::Kind::SatisfiesExpression(..)
        | full::Kind::TypeAssertionExpression(..) => assertion_fields(src, state, node),
        full::Kind::Block(..)
        | ArrayLiteralExpression(..) | ObjectLiteralExpression(..) => collection_fields(src, state, node),
        full::Kind::LoopDeclarations(id) => {
            let child = state.node(id).ok_or(io::ErrorKind::InvalidData)?;
            node_fields(src, state, child)
        }
        full::Kind::VariableDeclaration { .. } | full::Kind::VariableDeclarationList(..)
        | full::Kind::VariableStatement(_) => variable_fields(src, state, &node.kind),
        full::Kind::BindingElement { .. } => binding_fields(src, state, &node.kind),
        full::Kind::JsDocAllType => Ok(("JSDocAllType", String::new())),
        full::Kind::JsDocUnknownType => Ok(("JSDocUnknownType", String::new())),
        full::Kind::ArrayType(_)
        | full::Kind::IndexedAccessType(..) | full::Kind::JsDocNullableType(..)
        | full::Kind::JsDocNonNullableType(..) => postfix_type_fields(src, state, &node.kind),
        full::Kind::JsDocNamepathType => Ok(("JSDocNamepathType", String::from(r#"["type",null]"#))),
        full::Kind::Operator(k) => Ok((operator_kind(k)?, String::new())),
        full::Kind::NumericLiteral | full::Kind::BigIntLiteral | full::Kind::StringLiteral { .. }
        | full::Kind::NoSubstitutionTemplateLiteral | full::Kind::TemplateHead
        | full::Kind::TemplateMiddle | full::Kind::TemplateTail | full::Kind::TemplateExpression(..)
        | full::Kind::TemplateSpan(..) | full::Kind::TemplateLiteralType(..)
        | full::Kind::TemplateLiteralTypeSpan(..) | full::Kind::LiteralType(_)
        | full::Kind::RegularExpressionLiteral => literal_fields(src, state, node),
        full::Kind::ImportSpecifier { .. } | full::Kind::ExportSpecifier { .. } => specifier_fields(src, state, &node.kind),
        full::Kind::TypeLiteral(_)
        | full::Kind::IntersectionType(_) | full::Kind::UnionType(_) => type_list_fields(src, state, &node.kind),
        full::Kind::ImportClause { .. } => clause_fields(src, state, &node.kind),
        NamespaceImport(id) | NamespaceExport(id) => namespace_fields(src, state, &node.kind, id),
        QualifiedName { left, right } => qualified_fields(src, state, left, right, node.span.stop),
        JsxNamespacedName { namespace, name } => jsx_name_fields(src, state, namespace, name),
        full::Kind::Optional(head, question, ref action) => optional_fields(src, state, head, question, action),
        full::Kind::PropertyAccessExpression { .. }
        | full::Kind::ElementAccessExpression(..)
        | full::Kind::NonNullExpression(_)
        | full::Kind::HeritageBase(_) | full::Kind::ExpressionWithTypeArguments(..)
        | full::Kind::TaggedTemplateExpression(..)
        | full::Kind::CallExpression(..) | full::Kind::NewExpression(..) => access_fields(src, state, node),
        full::Kind::JsxClosingElement(id) => Ok(("JsxClosingElement", closing_fields(src, state, id)?)),
        full::Kind::TypeParameter { .. } | full::Kind::InferType(_) => type_parameter_fields(src, state, node),
        full::Kind::SingleParameter(_)
        | full::Kind::JsDocParameter(..)
        | full::Kind::ThisParameter { .. } | full::Kind::Parameter { .. }
        | full::Kind::ModifiedParameter { .. } => parameter_fields(src, state, node, None),
        MetaProperty { keyword, name } => meta_fields(src, state, keyword, name),
    )
}

fn parsed_json(src: &[u8], state: &full::Parser, parsed: &full::Parsed) -> io::Result<String> {
    let node = state.node(parsed.id).ok_or(io::ErrorKind::InvalidData)?;
    if node.span.start != parsed.span.start || node.span.stop != parsed.span.stop {
        return Err(io::Error::other("mismatched full node span"));
    }
    node_json(src, state, node)
}

fn terminator_json(value: full::Terminator) -> String {
    match value {
        full::Terminator::Written(Span { start, stop }) => {
            format!(r#"["written",{start},{stop}]"#)
        }
        full::Terminator::Inserted(pos, why) => {
            let reason = match why {
                full::Insertion::Eof => "eof",
                full::Insertion::CloseBrace => "closeBrace",
                full::Insertion::LineBreak => "lineBreak",
                full::Insertion::DoWhile => "doWhile",
            };
            format!(r#"["inserted",{pos},"{reason}"]"#)
        }
    }
}

fn jsx_rule(name: &str) -> io::Result<NodeRule> {
    Ok(match name {
        "jsx_element" => NodeRule::JsxElement,
        "jsx_fragment" => NodeRule::JsxFragment,
        "jsx_opening_element" => NodeRule::JsxOpeningElement,
        "jsx_self_closing_element" => NodeRule::JsxSelfClosingElement,
        "jsx_child" => NodeRule::JsxChild,
        "jsx_attribute" => NodeRule::JsxAttribute,
        "jsx_attributes" => NodeRule::JsxAttributes,
        "jsx_attribute_value" => NodeRule::JsxAttributeValue,
        "jsx_expression" => NodeRule::JsxExpression,
        "jsx_spread_attribute" => NodeRule::JsxSpreadAttribute,
        "jsx_spread_child" => NodeRule::JsxSpreadChild,
        _ => return Err(io::Error::other("unknown full rule")),
    })
}

fn statement_rule(name: &str) -> io::Result<NodeRule> {
    Ok(match name {
        "variable_declaration" => NodeRule::VariableDeclaration,
        "declaration_list" => NodeRule::DeclarationList,
        "using_declaration" => NodeRule::UsingDeclaration,
        "await_using_declaration" => NodeRule::AwaitUsingDeclaration,
        "variable_statement" => NodeRule::VariableStatement,
        "return_statement" => NodeRule::ReturnStatement,
        "throw_statement" => NodeRule::ThrowStatement,
        "expression_statement" => NodeRule::ExpressionStatement,
        "if_statement" => NodeRule::IfStatement,
        "with_statement" => NodeRule::WithStatement,
        "labelled_statement" => NodeRule::LabelledStatement,
        "while_statement" => NodeRule::WhileStatement,
        "do_statement" => NodeRule::DoStatement,
        "for_binding" => NodeRule::ForBinding,
        "for_init" => NodeRule::ForInit,
        "for_statement" => NodeRule::ForStatement,
        "iteration_statement" => NodeRule::IterationStatement,
        "case_clause" => NodeRule::CaseClause,
        "default_clause" => NodeRule::DefaultClause,
        "case_block" => NodeRule::CaseBlock,
        "switch_statement" => NodeRule::SwitchStatement,
        "catch_clause" => NodeRule::CatchClause,
        "finally_clause" => NodeRule::FinallyClause,
        "try_statement" => NodeRule::TryStatement,
        "statement_deep" => NodeRule::Statement,
        "exported_declaration" => NodeRule::ExportedDeclaration,
        "declaration" => NodeRule::Declaration,
        "block" => NodeRule::Block,
        "statement_list_item" => NodeRule::StatementListItem,
        _ => return jsx_rule(name),
    })
}

fn module_rule(name: &str) -> io::Result<NodeRule> {
    Ok(match name {
        "assert_clause" => NodeRule::AssertClause,
        "module_attributes" => NodeRule::ModuleAttributes,
        "module_specifier" => NodeRule::ModuleSpecifier,
        "export_assignment" => NodeRule::ExportAssignment,
        "export_default" => NodeRule::ExportDefault,
        "external_module_reference" => NodeRule::ExternalModuleReference,
        "module_reference" => NodeRule::ModuleReference,
        "import_equals_declaration" => NodeRule::ImportEqualsDeclaration,
        "import_declaration" => NodeRule::ImportDeclaration,
        "export_declaration" => NodeRule::ExportDeclaration,
        "attribute_entry" => NodeRule::AttributeEntry,
        "import_attributes" => NodeRule::ImportAttributes,
        "import_type_attributes" => NodeRule::ImportTypeAttributes,
        "import_type_body" => NodeRule::ImportTypeBody,
        "import_type" => NodeRule::ImportType,
        "module_declaration" => NodeRule::ModuleDeclaration,
        "namespace_body" => NodeRule::NamespaceBody,
        "ambient_module" => NodeRule::AmbientModule,
        "global_augmentation" => NodeRule::GlobalAugmentation,
        "module_block" => NodeRule::ModuleBlock,
        _ => statement_rule(name)?,
    })
}

fn depth_rule(name: &str) -> io::Result<(NodeRule, usize)> {
    let (name, depth) = match name.strip_suffix("_shallow") {
        Some(base) => (base, 1),
        None => (name, 64),
    };
    let rule = match name {
        "type_argument" => NodeRule::TypeArgument,
        "type_parameter" => NodeRule::TypeParameter,
        "parenthesized_type" => NodeRule::ParenthesizedType,
        "primary_type" => NodeRule::PrimaryType,
        "type_reference" => NodeRule::TypeReference,
        "type_query" => NodeRule::TypeQuery,
        "tuple_type" => NodeRule::TupleType,
        "jsdoc_function_type" => NodeRule::JsdocFunctionType,
        "jsdoc_parameter" => NodeRule::JsdocParameter,
        "jsdoc_parameter_type" => NodeRule::JsdocParameterType,
        "tuple_element" => NodeRule::TupleElement,
        "tuple_element_type" => NodeRule::TupleElementType,
        "named_tuple_member" => NodeRule::NamedTupleMember,
        "optional_type" => NodeRule::OptionalType,
        "rest_type" => NodeRule::RestType,
        "type_member" => NodeRule::TypeMember,
        "named_signature" => NodeRule::NamedSignature,
        "type_literal" => NodeRule::TypeLiteral,
        "jsdoc_question_type" => NodeRule::JsdocQuestionType,
        "jsdoc_non_nullable_type" => NodeRule::JsdocNonNullableType,
        "parameter" => NodeRule::Parameter,
        "this_parameter" => NodeRule::ThisParameter,
        "annotation" => NodeRule::Annotation,
        "return_annotation" => NodeRule::ReturnAnnotation,
        "signature_return" => NodeRule::SignatureReturn,
        "type_or_predicate" => NodeRule::TypeOrPredicate,
        "type_predicate" => NodeRule::TypePredicate,
        "asserts_predicate" => NodeRule::AssertsPredicate,
        "mapped_type" => NodeRule::MappedType,
        "mapped_type_parameter" => NodeRule::MappedTypeParameter,
        "remap" => NodeRule::Remap,
        "type_alias_declaration" => NodeRule::TypeAliasDeclaration,
        "type_alias_body" => NodeRule::TypeAliasBody,
        "function_type" => NodeRule::FunctionType,
        "function_declaration" => NodeRule::FunctionDeclaration,
        "function_expression" => NodeRule::FunctionExpression,
        "type_operator" => NodeRule::TypeOperator,
        "index_signature" => NodeRule::IndexSignature,
        "call_signature" => NodeRule::CallSignature,
        "class_element" => NodeRule::ClassElement,
        "constructor_declaration" => NodeRule::ConstructorDeclaration,
        "static_block" => NodeRule::StaticBlock,
        "property_declaration" => NodeRule::PropertyDeclaration,
        "auto_accessor" => NodeRule::AutoAccessor,
        "get_accessor" => NodeRule::GetAccessor,
        "set_accessor" => NodeRule::SetAccessor,
        "method_declaration" => NodeRule::MethodDeclaration,
        "accessor_signature" => NodeRule::AccessorSignature,
        "constructor_type" => NodeRule::ConstructorType,
        "intersection_type" => NodeRule::IntersectionType,
        "union_type" => NodeRule::UnionType,
        "postfix_type" => NodeRule::PostfixType,
        "heritage_element" => NodeRule::HeritageElement,
        "heritage_clause" => NodeRule::HeritageClause,
        "class_declaration" => NodeRule::ClassDeclaration,
        "class_expression" => NodeRule::ClassExpression,
        "interface_declaration" => NodeRule::InterfaceDeclaration,
        "enum_declaration" => NodeRule::EnumDeclaration,
        "enum_member" => NodeRule::EnumMember,
        "infer_type" => NodeRule::InferType,
        "decorator" => NodeRule::Decorator,
        "decorator_expression" => NodeRule::DecoratorExpression,
        "update_expression" => NodeRule::UpdateExpression,
        "await_expression" => NodeRule::AwaitExpression,
        "unary_expression" => NodeRule::UnaryExpression,
        "type_assertion" => NodeRule::TypeAssertion,
        "exponentiation_expression" => NodeRule::ExponentiationExpression,
        "multiplicative" => NodeRule::Multiplicative,
        "additive" => NodeRule::Additive,
        "shift" => NodeRule::Shift,
        "relational" => NodeRule::Relational,
        "equality" => NodeRule::Equality,
        "bitwise_and" => NodeRule::BitwiseAnd,
        "bitwise_xor" => NodeRule::BitwiseXor,
        "bitwise_or" => NodeRule::BitwiseOr,
        "logical_and" => NodeRule::LogicalAnd,
        "logical_or" => NodeRule::LogicalOr,
        "conditional_expression" => NodeRule::ConditionalExpression,
        "conditional_type" => NodeRule::ConditionalType,
        "type" => NodeRule::Type,
        _ => module_rule(name)?,
    };
    Ok((rule, depth))
}

fn node_rule(name: &str) -> io::Result<(NodeRule, usize)> {
    Ok(match name {
        "type_seven" => (NodeRule::Type, 7),
        "type_eight" => (NodeRule::Type, 8),
        "binding_identifier" => (NodeRule::BindingIdentifier, 1),
        "binding_name" => (NodeRule::BindingName, 2),
        "binding_element" => (NodeRule::BindingElement, 64),
        "binding_property" => (NodeRule::BindingProperty, 64),
        "array_binding_pattern" => (NodeRule::ArrayBindingPattern, 64),
        "object_binding_pattern" => (NodeRule::ObjectBindingPattern, 64),
        "property_name" => (NodeRule::PropertyName, 64),
        "computed_name" => (NodeRule::ComputedName, 64),
        "element_access" => (NodeRule::ElementAccess, 64),
        "element_access_shallow" => (NodeRule::ElementAccess, 1),
        "member_expression" => (NodeRule::MemberExpression, 64),
        "left_hand_side" => (NodeRule::LeftHandSide, 64),
        "spread_element" => (NodeRule::SpreadElement, 64),
        "array_element" => (NodeRule::ArrayElement, 64),
        "argument" => (NodeRule::Argument, 64),
        "array_literal" => (NodeRule::ArrayLiteral, 64),
        "primary_expression" => (NodeRule::PrimaryExpression, 64),
        "primary_expression_shallow" => (NodeRule::PrimaryExpression, 1),
        "new_expression" => (NodeRule::NewExpression, 64),
        "object_literal" => (NodeRule::ObjectLiteral, 64),
        "property" => (NodeRule::Property, 64),
        "property_shallow" => (NodeRule::Property, 1),
        "statement" => (NodeRule::Statement, 2),
        "property_identifier" => (NodeRule::PropertyIdentifier, 1),
        "identifier_reference" => (NodeRule::IdentifierReference, 1),
        "label_identifier" => (NodeRule::LabelIdentifier, 1),
        "private_name" => (NodeRule::PrivateName, 1),
        "this_expression" => (NodeRule::ThisExpression, 1),
        "this_type" => (NodeRule::ThisType, 1),
        "async_arrow_head" => (NodeRule::AsyncArrowHead, 1),
        "keyword_type" => (NodeRule::KeywordType, 1),
        "modifier" => (NodeRule::Modifier, 1),
        "super_keyword" => (NodeRule::SuperKeyword, 1),
        "literal" => (NodeRule::Literal, 1),
        "literal_type" => (NodeRule::LiteralType, 1),
        "jsx_opening_fragment" => (NodeRule::JsxOpeningFragment, 1),
        "jsx_closing_fragment" => (NodeRule::JsxClosingFragment, 1),
        "jsx_namespaced_name" => (NodeRule::JsxNamespacedName, 1),
        "jsx_attribute_name" => (NodeRule::JsxAttributeName, 2),
        "jsx_member_name" => (NodeRule::JsxMemberName, 3),
        "jsx_tag_name" => (NodeRule::JsxTagName, 4),
        "jsx_closing_element" => (NodeRule::JsxClosingElement, 5),
        "break_statement" => (NodeRule::BreakStatement, 3),
        "continue_statement" => (NodeRule::ContinueStatement, 3),
        "debugger_statement" => (NodeRule::DebuggerStatement, 3),
        "empty_statement" => (NodeRule::EmptyStatement, 1),
        "semicolon_element" => (NodeRule::SemicolonElement, 1),
        "rest_binding" => (NodeRule::RestBinding, 1),
        "rest_parameter" => (NodeRule::RestParameter, 1),
        "jsdoc_all_type" => (NodeRule::JsdocAllType, 1),
        "jsdoc_namepath_type" => (NodeRule::JsdocNamepathType, 1),
        "readonly_modifier" => (NodeRule::ReadonlyModifier, 1),
        "optional_modifier" => (NodeRule::OptionalModifier, 1),
        "definite_assignment" => (NodeRule::DefiniteAssignment, 1),
        "assignment_operator" => (NodeRule::AssignmentOperator, 1),
        "assignment_expression" => (NodeRule::AssignmentExpression, 64),
        "assignment_expression_deep" => (NodeRule::AssignmentExpression, 128),
        "arrow_function" => (NodeRule::ArrowFunction, 64),
        "arrow_function_shallow" => (NodeRule::ArrowFunction, 1),
        "yield_expression" => (NodeRule::YieldExpression, 64),
        "expression" => (NodeRule::Expression, 64),
        "template_expression" => (NodeRule::TemplateExpression, 64),
        "template_span" => (NodeRule::TemplateSpan, 64),
        "tagged_template" => (NodeRule::TaggedTemplate, 64),
        "tagged_template_span" => (NodeRule::TaggedTemplateSpan, 64),
        "template_literal_type" => (NodeRule::TemplateLiteralType, 64),
        "template_type_span" => (NodeRule::TemplateTypeSpan, 64),
        "import_head" => (NodeRule::ImportHead, 1),
        "super_expression" => (NodeRule::SuperExpression, 2),
        "identifier_or_keyword" => (NodeRule::IdentifierOrKeyword, 2),
        "meta_property" => (NodeRule::MetaProperty, 3),
        "module_export_name" => (NodeRule::ModuleExportName, 3),
        "import_specifier" => (NodeRule::ImportSpecifier, 4),
        "export_specifier" => (NodeRule::ExportSpecifier, 4),
        "named_imports" => (NodeRule::NamedImports, 5),
        "named_exports" => (NodeRule::NamedExports, 5),
        "namespace_segment" => (NodeRule::NamespaceSegment, 3),
        "namespace_export_declaration" => (NodeRule::NamespaceExportDeclaration, 3),
        "namespace_import" => (NodeRule::NamespaceImport, 2),
        "namespace_export" => (NodeRule::NamespaceExport, 4),
        "named_bindings" => (NodeRule::NamedBindings, 6),
        "export_clause" => (NodeRule::ExportClause, 6),
        "import_clause" => (NodeRule::ImportClause, 7),
        "single_parameter" => (NodeRule::SingleParameter, 2),
        "property_access" => (NodeRule::PropertyAccess, 2),
        "qualified_name" => (NodeRule::QualifiedName, 3),
        "entity_name" => (NodeRule::EntityName, 4),
        _ => return depth_rule(name),
    })
}

fn rule_context(scope: &str) -> io::Result<full::Context> {
    let (scope, class_member) = if let Some(base) = scope.strip_suffix("ClassAsync") {
        (
            base,
            Some(full::ClassMemberFlags {
                is_async: true,
                declared: false,
                accessor: false,
            }),
        )
    } else if let Some(base) = scope.strip_suffix("ClassMember") {
        (
            base,
            Some(full::ClassMemberFlags {
                is_async: false,
                declared: false,
                accessor: false,
            }),
        )
    } else {
        (scope, None)
    };
    let (scope, async_modifier) = match scope.strip_suffix("DeclAsync") {
        Some(base) => (base, true),
        None => (scope, false),
    };
    let (scope, declaration_export) = if let Some(base) = scope.strip_suffix("DeclDefault") {
        (base, Some(true))
    } else if let Some(base) = scope.strip_suffix("DeclExport") {
        (base, Some(false))
    } else {
        (scope, None)
    };
    let (scope, allow_conditional_type) = match scope.strip_suffix("Bound") {
        Some(base) => (base, false),
        None => (scope, true),
    };
    let (scope, allow_arrow_return) = match scope.strip_suffix("NoArrowReturn") {
        Some(base) => (base, false),
        None => (scope, true),
    };
    let (scope, allow_in) = match scope.strip_suffix("NoIn") {
        Some(base) => (base, false),
        None => (scope, true),
    };
    let (scope, parameter_outer_await) = match scope.strip_suffix("OuterAwait") {
        Some(base) => (base, true),
        None => (scope, false),
    };
    let (scope, permit_const_modifier, stop_at_static_block) = match scope {
        "root" => ("ordinary", false, false),
        "permitConst" => ("ordinary", true, false),
        "stopStatic" => ("ordinary", true, true),
        _ => (scope, false, false),
    };
    let (scope, jsx_entry) = match scope {
        "jsxUnary" => ("ordinary", full::JsxEntry::Unary),
        "jsxChild" => ("ordinary", full::JsxEntry::Child),
        "jsxAttribute" => ("ordinary", full::JsxEntry::Attribute),
        _ => (scope, full::JsxEntry::Expression),
    };
    let (scope, type_probe) = match scope {
        "typeProbe" => ("ordinary", true),
        "ambientProbe" => ("ambient", true),
        _ => (scope, false),
    };
    let (yield_context, await_context, ambient) = match scope {
        "ordinary" => (false, false, false),
        "generator" => (true, false, false),
        "asyncFunction" | "exportBody" => (false, true, false),
        "ambientExport" => (false, true, true),
        "asyncGenerator" => (true, true, false),
        "ambient" => (false, false, true),
        _ => return Err(io::Error::other("unknown function context")),
    };
    Ok(full::Context {
        allow_conditional_type,
        allow_in,
        yield_context,
        await_context,
        parameter_outer_await,
        allow_arrow_return,
        ambient,
        type_probe,
        jsx_entry,
        declaration_export,
        async_modifier,
        class_member,
        permit_const_modifier,
        stop_at_static_block,
        ..full::Context::root()
    })
}

fn pending_name(target: Rule) -> io::Result<&'static str> {
    if matches!(target, Rule::Node(NodeRule::JsdocParameterType)) {
        Ok("jsdoc_parameter_type")
    } else if matches!(target, Rule::Node(NodeRule::ExportedDeclaration)) {
        Ok("exported_declaration")
    } else {
        Err(io::Error::other("unexpected pending rule"))
    }
}

fn probe_rule(name: &str) -> io::Result<(Rule, usize)> {
    Ok(match name {
        "modifier_list" => (Rule::Items(ItemsRule::ModifierList), 2),
        "type_member_list" => (Rule::Items(ItemsRule::TypeMemberList), 64),
        "type_member_list_shallow" => (Rule::Items(ItemsRule::TypeMemberList), 1),
        "file" => (Rule::Items(ItemsRule::File), 64),
        "file_shallow" => (Rule::Items(ItemsRule::File), 1),
        "statement_list" => (Rule::Items(ItemsRule::StatementList), 64),
        "statement_list_deep" => (Rule::Items(ItemsRule::StatementList), 128),
        "statement_list_shallow" => (Rule::Items(ItemsRule::StatementList), 1),
        "jsx_children" => (Rule::Items(ItemsRule::JsxChildren), 64),
        "jsx_children_shallow" => (Rule::Items(ItemsRule::JsxChildren), 1),
        "decorator_list" => (Rule::Items(ItemsRule::DecoratorList), 64),
        "decorator_list_shallow" => (Rule::Items(ItemsRule::DecoratorList), 1),
        "array_elements" => (Rule::Items(ItemsRule::ArrayElements), 64),
        "property_list" => (Rule::Items(ItemsRule::PropertyList), 64),
        "arguments" => (Rule::Delimited(Arguments), 64),
        "class_body" => (
            Rule::Delimited(seedbed_typescript::DelimitedRule::ClassBody),
            64,
        ),
        "class_body_shallow" => (
            Rule::Delimited(seedbed_typescript::DelimitedRule::ClassBody),
            1,
        ),
        "type_parameters" => (Rule::Delimited(TypeParameters), 64),
        "type_parameters_shallow" => (Rule::Delimited(TypeParameters), 1),
        "jsdoc_parameters" => (Rule::Delimited(JsdocParameters), 64),
        "jsdoc_parameters_shallow" => (Rule::Delimited(JsdocParameters), 1),
        "index_parameters" => (
            Rule::Delimited(seedbed_typescript::DelimitedRule::IndexParameters),
            64,
        ),
        "parameter_list" => (Rule::Delimited(ParameterList), 64),
        "parameter_list_shallow" => (Rule::Delimited(ParameterList), 1),
        "parenthesized_head" => (Rule::Delimited(ParenthesizedHead), 64),
        "parenthesized_head_shallow" => (Rule::Delimited(ParenthesizedHead), 1),
        "generic_arrow_head" => (Rule::Delimited(GenericArrowHead), 64),
        "generic_arrow_head_shallow" => (Rule::Delimited(GenericArrowHead), 1),
        "optional_suffix" => (Rule::Access(AccessRule::OptionalSuffix), 64),
        "optional_suffix_shallow" => (Rule::Access(AccessRule::OptionalSuffix), 1),
        "optional_chain" => (Rule::Chain(ChainRule::OptionalChain), 64),
        "optional_chain_shallow" => (Rule::Chain(ChainRule::OptionalChain), 1),
        "type_arguments" => (Rule::Delimited(TypeArguments), 64),
        "type_arguments_shallow" => (Rule::Delimited(TypeArguments), 1),
        "type_arguments_in_expression" => (Rule::Delimited(TypeArgumentsInExpression), 64),
        "type_arguments_in_expression_shallow" => (Rule::Delimited(TypeArgumentsInExpression), 1),
        "automatic_semicolon" => (Rule::Terminator(TerminatorRule::AutomaticSemicolon), 1),
        "for_separator" => (Rule::Terminator(TerminatorRule::ForSeparator), 1),
        "terminator" => (Rule::Terminator(TerminatorRule::Terminator), 2),
        "do_while_terminator" => (Rule::Terminator(TerminatorRule::DoWhileTerminator), 3),
        "type_member_terminator" => (Rule::Terminator(TerminatorRule::TypeMemberTerminator), 3),
        _ => {
            let (node, depth) = node_rule(name)?;
            (Rule::Node(node), depth)
        }
    })
}

fn incremental_expression(rule: Rule) -> bool {
    matches!(
        rule,
        Rule::Node(
            NodeRule::AssignmentExpression
                | NodeRule::ArrowFunction
                | NodeRule::YieldExpression
                | NodeRule::Expression
                | NodeRule::UpdateExpression
                | NodeRule::AwaitExpression
                | NodeRule::UnaryExpression
                | NodeRule::TypeAssertion
                | NodeRule::ExponentiationExpression
                | NodeRule::Multiplicative
                | NodeRule::Additive
                | NodeRule::Shift
                | NodeRule::Relational
                | NodeRule::Equality
                | NodeRule::BitwiseAnd
                | NodeRule::BitwiseXor
                | NodeRule::BitwiseOr
                | NodeRule::LogicalAnd
                | NodeRule::LogicalOr
                | NodeRule::JsxElement
                | NodeRule::JsxFragment
                | NodeRule::JsxOpeningElement
                | NodeRule::JsxSelfClosingElement
                | NodeRule::JsxChild
                | NodeRule::JsxAttribute
                | NodeRule::JsxAttributes
                | NodeRule::JsxAttributeValue
                | NodeRule::JsxExpression
                | NodeRule::JsxSpreadAttribute
                | NodeRule::JsxSpreadChild
                | NodeRule::ConditionalExpression
        )
    )
}

fn incremental_statement(rule: Rule) -> bool {
    matches!(
        rule,
        Rule::Node(
            NodeRule::Statement
                | NodeRule::VariableDeclaration
                | NodeRule::DeclarationList
                | NodeRule::UsingDeclaration
                | NodeRule::AwaitUsingDeclaration
                | NodeRule::VariableStatement
                | NodeRule::ReturnStatement
                | NodeRule::ThrowStatement
                | NodeRule::ExpressionStatement
                | NodeRule::IfStatement
                | NodeRule::WithStatement
                | NodeRule::LabelledStatement
                | NodeRule::WhileStatement
                | NodeRule::DoStatement
                | NodeRule::ForBinding
                | NodeRule::ForInit
                | NodeRule::ForStatement
                | NodeRule::IterationStatement
                | NodeRule::CaseClause
                | NodeRule::DefaultClause
                | NodeRule::CaseBlock
                | NodeRule::SwitchStatement
                | NodeRule::CatchClause
                | NodeRule::FinallyClause
                | NodeRule::TryStatement
                | NodeRule::Block
                | NodeRule::ExportedDeclaration
                | NodeRule::Declaration
                | NodeRule::StatementListItem
        )
    )
}

fn incremental_type(rule: Rule) -> bool {
    matches!(
        rule,
        Rule::Node(
            NodeRule::ConditionalType
                | NodeRule::Type
                | NodeRule::TypeArgument
                | NodeRule::TypeParameter
                | NodeRule::ParenthesizedType
                | NodeRule::PrimaryType
                | NodeRule::TypeReference
                | NodeRule::TypeQuery
                | NodeRule::TupleType
                | NodeRule::TupleElement
                | NodeRule::TupleElementType
                | NodeRule::NamedTupleMember
                | NodeRule::OptionalType
                | NodeRule::RestType
                | NodeRule::JsdocFunctionType
                | NodeRule::JsdocParameter
                | NodeRule::JsdocParameterType
                | NodeRule::TypeMember
                | NodeRule::NamedSignature
                | NodeRule::TypeLiteral
                | NodeRule::JsdocQuestionType
                | NodeRule::JsdocNonNullableType
                | NodeRule::Parameter
                | NodeRule::ThisParameter
                | NodeRule::Annotation
                | NodeRule::ReturnAnnotation
                | NodeRule::SignatureReturn
                | NodeRule::TypeOrPredicate
                | NodeRule::AssertClause
                | NodeRule::ModuleAttributes
                | NodeRule::ModuleSpecifier
                | NodeRule::ExportAssignment
                | NodeRule::ExportDefault
                | NodeRule::ExternalModuleReference
                | NodeRule::ModuleReference
                | NodeRule::ImportEqualsDeclaration
                | NodeRule::ImportDeclaration
                | NodeRule::ExportDeclaration
                | NodeRule::AttributeEntry
                | NodeRule::ImportAttributes
                | NodeRule::ImportTypeAttributes
                | NodeRule::ImportTypeBody
                | NodeRule::ImportType
                | NodeRule::TypePredicate
                | NodeRule::AssertsPredicate
                | NodeRule::TypeAliasDeclaration
                | NodeRule::TypeAliasBody
                | NodeRule::FunctionType
                | NodeRule::FunctionDeclaration
                | NodeRule::FunctionExpression
                | NodeRule::TypeOperator
                | NodeRule::IndexSignature
                | NodeRule::CallSignature
                | NodeRule::ClassElement
                | NodeRule::ConstructorDeclaration
                | NodeRule::StaticBlock
                | NodeRule::PropertyDeclaration
                | NodeRule::AutoAccessor
                | NodeRule::GetAccessor
                | NodeRule::SetAccessor
                | NodeRule::MethodDeclaration
                | NodeRule::AccessorSignature
                | NodeRule::ConstructorType
                | NodeRule::IntersectionType
                | NodeRule::UnionType
                | NodeRule::PostfixType
                | NodeRule::HeritageElement
                | NodeRule::HeritageClause
                | NodeRule::ClassDeclaration
                | NodeRule::ClassExpression
                | NodeRule::InterfaceDeclaration
                | NodeRule::ModuleDeclaration
                | NodeRule::NamespaceBody
                | NodeRule::AmbientModule
                | NodeRule::GlobalAugmentation
                | NodeRule::ModuleBlock
                | NodeRule::EnumDeclaration
                | NodeRule::EnumMember
                | NodeRule::InferType
                | NodeRule::MappedType
                | NodeRule::MappedTypeParameter
                | NodeRule::Remap
        )
    )
}

fn incremental_rule(rule: Rule) -> bool {
    if incremental_type(rule) || incremental_expression(rule) || incremental_statement(rule) {
        return true;
    }
    matches!(
        rule,
        Rule::Node(
            NodeRule::TemplateExpression
                | NodeRule::TemplateSpan
                | NodeRule::TaggedTemplate
                | NodeRule::TaggedTemplateSpan
                | NodeRule::TemplateLiteralType
                | NodeRule::TemplateTypeSpan
                | NodeRule::BindingName
                | NodeRule::BindingElement
                | NodeRule::BindingProperty
                | NodeRule::ArrayBindingPattern
                | NodeRule::ObjectBindingPattern
                | NodeRule::PropertyName
                | NodeRule::ComputedName
                | NodeRule::ElementAccess
                | NodeRule::MemberExpression
                | NodeRule::LeftHandSide
                | NodeRule::SpreadElement
                | NodeRule::ArrayElement
                | NodeRule::Argument
                | NodeRule::ArrayLiteral
                | NodeRule::PrimaryExpression
                | NodeRule::NewExpression
                | NodeRule::ObjectLiteral
                | NodeRule::Property
                | NodeRule::Decorator
                | NodeRule::DecoratorExpression
        ) | Rule::Items(
            ItemsRule::ArrayElements
                | ItemsRule::File
                | ItemsRule::StatementList
                | ItemsRule::PropertyList
                | ItemsRule::JsxChildren
                | ItemsRule::DecoratorList
                | ItemsRule::TypeMemberList
        ) | Rule::Access(AccessRule::OptionalSuffix)
            | Rule::Chain(ChainRule::OptionalChain)
            | Rule::Delimited(
                Arguments
                    | JsdocParameters
                    | seedbed_typescript::DelimitedRule::ClassBody
                    | seedbed_typescript::DelimitedRule::IndexParameters
                    | ParameterList
                    | ParenthesizedHead
                    | GenericArrowHead
                    | TypeArguments
                    | TypeArgumentsInExpression
                    | TypeParameters
            )
    )
}

fn file_indicator(state: &full::Parser, id: Option<full::NodeId>) -> io::Result<String> {
    let Some(id) = id else {
        return Ok(String::from("null"));
    };
    let Span { start, stop } = state.node(id).ok_or(io::ErrorKind::InvalidData)?.span;
    Ok(format!("[{start},{stop}]"))
}

fn first_diagnostic(reason: ParseError) -> io::Result<String> {
    let (kind, offset) = match reason {
        ParseError::Miss => return Ok(String::from(r#"{"error":"miss"}"#)),
        ParseError::Lexical(error) => crate::lex_error(error),
        ParseError::SyntaxError { offset } => ("syntaxError", offset),
        ParseError::Exhausted | ParseError::TooLarge => {
            return Err(io::Error::other("first pass exceeded resource limit"));
        }
    };
    Ok(format!(r#"{{"error":"{kind}","offset":{offset}}}"#))
}

fn file_kind(ext: &str) -> io::Result<FileKind> {
    Ok(match ext {
        "ts" => FileKind::Ts,
        "tsx" => FileKind::Tsx,
        "mts" => FileKind::Mts,
        "cts" => FileKind::Cts,
        "d.ts" => FileKind::Dts,
        "d.mts" => FileKind::Dmts,
        "d.cts" => FileKind::Dcts,
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    })
}

fn module_choices(
    src: &[u8],
    kind: FileKind,
) -> io::Result<(&'static str, &'static str, &'static str)> {
    use full::file_module::Indicator;
    use full::file_operation::{Failure, Reparse};

    let file = match full::parse_source_file(src, kind, 256) {
        Ok(file) => file,
        Err(Failure::Pragma(_)) => return Ok(("null", "null", "null")),
        Err(Failure::Parse(_)) => return Err(io::Error::other("file operation failed")),
    };
    let indicator = match file.module() {
        Indicator::Script => r#""script""#,
        Indicator::Explicit => r#""explicit""#,
        Indicator::ImportMeta => r#""import_meta""#,
    };
    let reparse = match file.reparse() {
        None => "null",
        Some(Reparse::Retain) => r#""retain""#,
        Some(Reparse::Replace) => r#""replace""#,
    };
    let source = if file.reparsed() {
        r#""reparsed""#
    } else {
        r#""single""#
    };
    Ok((indicator, reparse, source))
}

fn pragma_choices(src: &[u8]) -> (&'static str, &'static str, &'static str) {
    use full::pragma::entry::{
        Amd, Pragma, Reference, parse_amd_directive, parse_pragma, parse_reference_directive,
    };

    let item = parse_pragma(src);
    let pragma = match item {
        None => "null",
        Some(Pragma::Reference(..)) => r#""reference""#,
        Some(Pragma::Amd(_, Amd::Module(_))) => r#""amd_module""#,
        Some(Pragma::Amd(_, Amd::Dependency(..))) => r#""amd_dependency""#,
    };
    let reference = match parse_reference_directive(item) {
        None => "null",
        Some(Reference::NoDefaultLib) => r#""no_default_lib""#,
        Some(Reference::Types(..)) => r#""types""#,
        Some(Reference::Lib(..)) => r#""lib""#,
        Some(Reference::Path(..)) => r#""path""#,
        Some(Reference::Invalid) => r#""invalid""#,
    };
    let amd = match parse_amd_directive(item) {
        None => "null",
        Some(Amd::Module(_)) => r#""module""#,
        Some(Amd::Dependency(..)) => r#""dependency""#,
    };
    (pragma, reference, amd)
}

fn file_operations_row(src: &[u8], kind: FileKind) -> io::Result<String> {
    let (indicator, reparse, source) = module_choices(src, kind)?;
    let (pragma, reference, amd) = pragma_choices(src);
    Ok(format!(
        "{{\"source_file\":{source},\"pragma\":{pragma},\
         \"reference_directive\":{reference},\"amd_directive\":{amd},\
         \"external_module_indicator\":{indicator},\"reparse_module\":{reparse}}}"
    ))
}

fn source_pragma(issue: full::pragma::PragmaIssue) -> String {
    use full::pragma::PragmaIssue::{DuplicateModule, InvalidMode, InvalidReference};
    let (kind, Span { start, stop }) = match issue {
        InvalidReference(s) => ("invalidReference", s),
        InvalidMode(s) => ("invalidMode", s),
        DuplicateModule(s) => ("duplicateModule", s),
    };
    format!(r#"{{"error":"{kind}","span":[{start},{stop}]}}"#)
}

fn source_row(src: &[u8], mode: Mode, ext: &str) -> io::Result<String> {
    let kind = file_kind(ext)?;
    let parsed = match full::parse_source_file(src, kind, 256) {
        Ok(result) => result,
        Err(full::FileError::Pragma(issue)) => return Ok(source_pragma(issue)),
        Err(full::FileError::Parse(full::StageError::Parse(reason))) => {
            return first_diagnostic(reason);
        }
        Err(full::FileError::Parse(full::StageError::Pending(_))) => {
            return Err(io::Error::other("pending source file"));
        }
    };
    let state = parsed.state();
    if discriminant(&parsed.kind()) != discriminant(&kind)
        || discriminant(&state.mode) != discriminant(&mode)
    {
        return Err(io::Error::other("source file changed suffix or mode"));
    }
    source_snapshot(src, &parsed)
}

fn source_snapshot(src: &[u8], parsed: &full::SourceFile) -> io::Result<String> {
    let kind = parsed.kind();
    let state = parsed.state();
    let mut ctx = full::Context::root();
    ctx.ambient = kind.ambient();
    let hints = (
        parsed.possibly_contains_dynamic_import(),
        parsed.possibly_contains_import_meta(),
    );
    let flags = flags_with_hints(ctx, false, None, None, hints);
    let Span { start, stop } = parsed.span();
    let statements = items_json(src, state, parsed.statements())?;
    let eof = function_token("EndOfFileToken", parsed.eof(), ctx);
    let indicator = file_indicator(state, parsed.indicator())?;
    let reparsed = parsed.reparsed();
    let mut row = format!(
        "{{\"file\":{{\"kind\":\"SourceFile\",\"span\":[{start},{stop}],\"flags\":{flags},\
         \"fields\":[[\"statements\",{statements}],[\"endOfFileToken\",{eof}]]}},\
         \"indicator\":{indicator},\"reparsed\":{reparsed}}}"
    );
    super::append_trace(&mut row, parsed.trace())?;
    Ok(row)
}

fn selected_row(src: &[u8], mode: Mode, ext: &str) -> io::Result<String> {
    let kind = file_kind(ext)?;
    let selected = match full::file_reparse::read_selected(src, kind, 256) {
        Ok(result) => result,
        Err(full::StageError::Parse(reason)) => return first_diagnostic(reason),
        Err(full::StageError::Pending(_)) => return Err(io::Error::other("pending selection")),
    };
    let state = &selected.state;
    if discriminant(&selected.kind) != discriminant(&kind)
        || discriminant(&state.mode) != discriminant(&mode)
    {
        return Err(io::Error::other("selection changed file kind or mode"));
    }
    let reparsed = selected.reparsed();
    let items = &selected.statements;
    let (_, id) = full::file_module::parse_external_module_indicator(src, &selected);
    let indicator = file_indicator(state, id)?;
    let statements = items_json(src, state, items)?;
    let Span { start, stop } = selected.eof;
    let mut row = format!(
        "{{\"statements\":{statements},\"eof\":[{start},{stop}],\
         \"indicator\":{indicator},\"reparsed\":{reparsed}}}"
    );
    super::append_trace(&mut row, &state.log)?;
    Ok(row)
}

fn first_pass_row(src: &[u8], mode: Mode, ext: &str) -> io::Result<String> {
    let kind = file_kind(ext)?;
    let pass = match first_pass(src, kind, 256) {
        Ok(pass) => pass,
        Err(full::StageError::Parse(reason)) => return first_diagnostic(reason),
        Err(full::StageError::Pending(_)) => return Err(io::Error::other("pending first pass")),
    };
    if discriminant(&pass.kind) != discriminant(&kind)
        || discriminant(&pass.state.mode) != discriminant(&mode)
    {
        return Err(io::Error::other("first pass changed file kind or mode"));
    }
    let flags = full::file_module::select(src, &pass.state, &pass.entries);
    let indicator = file_indicator(&pass.state, flags.indicator)?;
    let candidates = flags
        .candidates
        .iter()
        .map(|&bit| if bit { "true" } else { "false" })
        .collect::<Vec<_>>()
        .join(",");
    let selection = format!(
        r#"{{"indicator":{indicator},"possible":{},"candidates":[{candidates}]}}"#,
        flags.possible
    );
    let mut entries = Vec::with_capacity(pass.entries.len());
    for entry in pass.entries {
        let start = entry.start;
        let stop = entry.item.span.stop;
        let lo = entry.tokens.start;
        let hi = entry.tokens.stop;
        let diagnostic = match entry.diagnostic {
            Some(reason) => first_diagnostic(reason)?,
            None => String::from("null"),
        };
        let node = parsed_json(src, &pass.state, &entry.item)?;
        entries.push(format!(
            "{{\"span\":[{start},{stop}],\"tokens\":[{lo},{hi}],\
             \"diagnostic\":{diagnostic},\"node\":{node}}}"
        ));
    }
    let mut row = format!(
        r#"{{"entries":[{}],"stop":{},"eof":[{},{}],"selection":{selection}}}"#,
        entries.join(","),
        pass.stop,
        pass.eof.start,
        pass.eof.stop
    );
    super::append_trace(&mut row, &pass.state.log)?;
    Ok(row)
}

pub(super) fn rule_row(src: &[u8], pos: usize, mode: Mode, input: &str) -> io::Result<String> {
    let (name, scope) = input.split_once('/').ok_or(io::ErrorKind::InvalidInput)?;
    if name == "check_registry" && scope == "ts" && pos == 0 && src.is_empty() {
        return Ok(checked::registry());
    }
    if name == "checks" && pos == 0 {
        return checked::row(src, mode, scope);
    }
    if name == "first_pass" && pos == 0 {
        return first_pass_row(src, mode, scope);
    }
    if name == "selected" && pos == 0 {
        return selected_row(src, mode, scope);
    }
    if name == "source_file" && pos == 0 {
        return source_row(src, mode, scope);
    }
    if name == "file_operations" && pos == 0 {
        return file_operations_row(src, file_kind(scope)?);
    }
    let (rule, depth) = probe_rule(name)?;
    let request = full::Request {
        pos,
        depth,
        context: rule_context(scope)?,
    };
    let mut state = full::Parser::empty(mode);
    let incremental = incremental_rule(rule);
    let result = if incremental {
        full::probe_incremental(src, &mut state, request, rule)
    } else {
        full::parse_rule(src, &mut state, request, rule)
    };
    let mut row = match result {
        Ok(full::Value::Items(items)) => items_json(src, &state, &items)?,
        Ok(full::Value::Delimited(Span { start, stop }, items)) => {
            let values = items_json(src, &state, &items)?;
            format!(r#"{{"span":[{start},{stop}],"items":{values}}}"#)
        }
        Ok(full::Value::Node(parsed))
            if matches!(rule, Rule::Node(NodeRule::JsxAttributeValue)) =>
        {
            let value = state.node(parsed.id).ok_or(io::ErrorKind::InvalidData)?;
            if value.span.start != parsed.span.start || value.span.stop != parsed.span.stop {
                return Err(io::ErrorKind::InvalidData.into());
            }
            jsx_value(src, &state, parsed.id)?
        }
        Ok(full::Value::Node(parsed)) => parsed_json(src, &state, &parsed)?,
        Ok(full::Value::At(parsed, stop)) => {
            let value = parsed_json(src, &state, &parsed)?;
            format!("[{value},{stop}]")
        }
        Ok(full::Value::Access(item)) => suffix_json(src, &state, &item)?,
        Ok(full::Value::Chain(chain)) => chain_json(src, &state, &chain)?,
        Ok(full::Value::Terminator(value)) => terminator_json(value),
        Err(full::StageError::Parse(ParseError::Miss)) => String::from("null"),
        Err(full::StageError::Pending(target)) if incremental => {
            let name = pending_name(target)?;
            format!(r#"{{"pending":"{name}"}}"#)
        }
        Err(full::StageError::Parse(ParseError::Exhausted)) if incremental => {
            return Ok(String::from(r#"{"error":"exhausted"}"#));
        }
        Err(full::StageError::Pending(_)) => return Err(io::Error::other("pending full rule")),
        Err(full::StageError::Parse(ParseError::SyntaxError { offset })) => {
            return Ok(format!(r#"{{"error":"syntaxError","offset":{offset}}}"#));
        }
        Err(full::StageError::Parse(ParseError::Lexical(error))) => {
            let (kind, offset) = crate::lex_error(error);
            return Ok(format!(r#"{{"error":"{kind}","offset":{offset}}}"#));
        }
        Err(full::StageError::Parse(ParseError::TooLarge | ParseError::Exhausted)) => {
            return Err(io::Error::other("full parser resource limit"));
        }
    };
    super::append_trace(&mut row, &state.log)?;
    Ok(row)
}

#[cfg(test)]
mod tests {
    use super::rule_context;

    #[test]
    fn arrow_return_scope_preserves_independent_context_flags() {
        assert!(rule_context("ordinary").unwrap().allow_arrow_return);
        let ctx = rule_context("asyncGeneratorOuterAwaitNoInNoArrowReturn").unwrap();
        assert!(!ctx.allow_arrow_return && !ctx.allow_in);
        assert!(ctx.yield_context && ctx.await_context && ctx.parameter_outer_await);
    }
}
