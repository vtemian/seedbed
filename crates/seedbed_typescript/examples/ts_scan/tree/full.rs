use std::io;

use seedbed_typescript::{Mode, NodeRule, ParseError, Rule, Span, full};

fn flags(ctx: full::Context) -> String {
    format!(
        "{{\"ambient\":{},\"optionalChain\":false,\"disallowIn\":{},\
         \"yieldContext\":{},\"decorator\":{},\"awaitContext\":{},\
         \"disallowConditionalTypes\":{},\"inWithStatement\":{},\
         \"possiblyContainsDynamicImport\":false,\"possiblyContainsImportMeta\":false,\
         \"namespaceKeyword\":false,\"nestedNamespace\":false,\"globalAugmentation\":false,\
         \"declarationKind\":null,\"missingDeclarations\":false}}",
        ctx.ambient,
        !ctx.allow_in,
        ctx.yield_context,
        ctx.decorator,
        ctx.await_context,
        !ctx.allow_conditional_type,
        ctx.in_with_statement,
    )
}

fn node_json(src: &[u8], state: &full::Parser, parsed: full::Parsed) -> io::Result<String> {
    let node = state.node(parsed.id).ok_or(io::ErrorKind::InvalidData)?;
    let Span { start, stop } = node.span;
    if start != parsed.span.start || stop != parsed.span.stop {
        return Err(io::Error::other("mismatched full node span"));
    }
    let flags = flags(node.context);
    match node.kind {
        full::Kind::Identifier => {
            let raw = super::spelling(src, node.span)?;
            let value = super::identifier_value(src, node.span)?;
            Ok(format!(
                "{{\"kind\":\"Identifier\",\"span\":[{start},{stop}],\"flags\":{flags},\
                 \"fields\":[[\"escapedText\",[{raw},{value}]]]}}"
            ))
        }
    }
}

pub(super) fn rule_row(src: &[u8], pos: usize, mode: Mode, input: &str) -> io::Result<String> {
    let (name, scope) = input.split_once('/').ok_or(io::ErrorKind::InvalidInput)?;
    let rule = match name {
        "binding_identifier" => NodeRule::BindingIdentifier,
        "property_identifier" => NodeRule::PropertyIdentifier,
        "identifier_reference" => NodeRule::IdentifierReference,
        "label_identifier" => NodeRule::LabelIdentifier,
        _ => return Err(io::Error::other("unknown full rule")),
    };
    let (yield_context, await_context) = match scope {
        "ordinary" => (false, false),
        "generator" => (true, false),
        "asyncFunction" => (false, true),
        "asyncGenerator" => (true, true),
        _ => return Err(io::Error::other("unknown function context")),
    };
    let request = full::Request {
        pos,
        depth: 1,
        context: full::Context {
            yield_context,
            await_context,
            ..full::Context::root()
        },
    };
    let mut state = full::Parser::empty(mode);
    let mut row = match full::parse_rule(src, &mut state, request, Rule::Node(rule)) {
        Ok(full::Value::Node(parsed)) => node_json(src, &state, parsed)?,
        Err(full::StageError::Parse(ParseError::Miss)) => String::from("null"),
        Err(full::StageError::Pending(_)) => return Err(io::Error::other("pending full rule")),
        Err(full::StageError::Parse(_)) => return Err(io::Error::other("failed full rule")),
    };
    super::append_trace(&mut row, &state.log)?;
    Ok(row)
}
