use crate::error::ParseError;
use crate::parser::clause::{parse_export_clause, parse_import_clause, parse_named_bindings};
use crate::parser::entity::parse_entity_name;
use crate::parser::export_namespace::parse_namespace_export_declaration;
use crate::parser::full::{Chain, Items, Parsed, Parser, Request, Suffix};
use crate::parser::jsdoc_path::parse_jsdoc_namepath_type;
use crate::parser::jsx_delimiter::{parse_jsx_closing_fragment, parse_jsx_opening_fragment};
use crate::parser::jsx_member::{
    parse_jsx_closing_element, parse_jsx_member_name, parse_jsx_tag_name,
};
use crate::parser::jsx_word::{parse_jsx_attribute_name, parse_jsx_namespaced_name};
use crate::parser::jump::{
    parse_break_statement, parse_continue_statement, parse_debugger_statement,
};
use crate::parser::keyword_head::{
    parse_identifier_or_keyword, parse_import_head, parse_meta_property, parse_super_expression,
};
use crate::parser::literal_type::parse_literal_type;
use crate::parser::modifier::parse_modifier;
use crate::parser::modifier_list::parse_modifier_list;
use crate::parser::named::{
    parse_module_export_name, parse_namespace_segment, parse_property_access,
    parse_single_parameter,
};
use crate::parser::named_list::{parse_named_exports, parse_named_imports};
use crate::parser::namespace_word::{parse_namespace_export, parse_namespace_import};
use crate::parser::primary::{
    parse_binding_identifier, parse_identifier_reference, parse_label_identifier, parse_literal,
    parse_private_name, parse_property_identifier, parse_super_keyword, parse_this_expression,
};
use crate::parser::punctuation::{
    parse_assignment_operator, parse_definite_assignment, parse_empty_statement,
    parse_jsdoc_all_type, parse_rest_binding, parse_rest_parameter, parse_semicolon_element,
};
use crate::parser::qualified::parse_qualified_name;
use crate::parser::rule::{ItemsRule, NodeRule, Rule, TerminatorRule};
use crate::parser::signed::{parse_optional_modifier, parse_readonly_modifier};
use crate::parser::specifier::{parse_export_specifier, parse_import_specifier};
use crate::parser::terminator::{
    Terminator, parse_automatic_semicolon, parse_do_while_terminator, parse_for_separator,
    parse_terminator, parse_type_member_terminator,
};
use crate::parser::type_word::{parse_async_arrow_head, parse_keyword_type, parse_this_type};
use crate::text::Span;
use alloc::boxed::Box;

pub enum StageError {
    Parse(ParseError),
    Pending(Rule),
}

pub enum Value {
    Node(Parsed),
    Items(Items),
    Delimited(Span, Items),
    At(Parsed, usize),
    Access(Box<Suffix>),
    Chain(Chain),
    Terminator(Terminator),
}

fn node_result(result: Result<Parsed, ParseError>) -> Result<Value, StageError> {
    match result {
        Ok(node) => Ok(Value::Node(node)),
        Err(error) => Err(StageError::Parse(error)),
    }
}

fn items_result(result: Result<Items, ParseError>) -> Result<Value, StageError> {
    match result {
        Ok(items) => Ok(Value::Items(items)),
        Err(error) => Err(StageError::Parse(error)),
    }
}

fn at_result(result: Result<(Parsed, usize), ParseError>) -> Result<Value, StageError> {
    match result {
        Ok((node, stop)) => Ok(Value::At(node, stop)),
        Err(error) => Err(StageError::Parse(error)),
    }
}

fn terminator_result(result: Result<Terminator, ParseError>) -> Result<Value, StageError> {
    match result {
        Ok(value) => Ok(Value::Terminator(value)),
        Err(error) => Err(StageError::Parse(error)),
    }
}

fn unavailable(rule: Rule, depth: usize) -> Result<Value, StageError> {
    if depth == 0 {
        Err(StageError::Parse(ParseError::Exhausted))
    } else {
        Err(StageError::Pending(rule))
    }
}

fn terminator_rule(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: TerminatorRule,
) -> Result<Value, StageError> {
    match rule {
        TerminatorRule::AutomaticSemicolon => {
            terminator_result(parse_automatic_semicolon(src, state, request))
        }
        TerminatorRule::DoWhileTerminator => {
            terminator_result(parse_do_while_terminator(src, state, request))
        }
        TerminatorRule::ForSeparator => terminator_result(parse_for_separator(src, state, request)),
        TerminatorRule::Terminator => terminator_result(parse_terminator(src, state, request)),
        TerminatorRule::TypeMemberTerminator => {
            terminator_result(parse_type_member_terminator(src, state, request))
        }
    }
}

pub fn parse_rule(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    match rule {
        Rule::Node(NodeRule::BindingIdentifier) => {
            node_result(parse_binding_identifier(src, state, request))
        }
        Rule::Node(NodeRule::PropertyIdentifier) => {
            node_result(parse_property_identifier(src, state, request))
        }
        Rule::Node(NodeRule::IdentifierReference) => {
            node_result(parse_identifier_reference(src, state, request))
        }
        Rule::Node(NodeRule::LabelIdentifier) => {
            node_result(parse_label_identifier(src, state, request))
        }
        Rule::Node(NodeRule::ThisExpression) => {
            node_result(parse_this_expression(src, state, request))
        }
        Rule::Node(NodeRule::SuperKeyword) => node_result(parse_super_keyword(src, state, request)),
        Rule::Node(NodeRule::PrivateName) => node_result(parse_private_name(src, state, request)),
        Rule::Node(NodeRule::Literal) => node_result(parse_literal(src, state, request)),
        Rule::Node(NodeRule::SuperExpression) => {
            node_result(parse_super_expression(src, state, request))
        }
        Rule::Node(NodeRule::ImportHead) => node_result(parse_import_head(src, state, request)),
        Rule::Node(NodeRule::IdentifierOrKeyword) => {
            node_result(parse_identifier_or_keyword(src, state, request))
        }
        Rule::Node(NodeRule::MetaProperty) => node_result(parse_meta_property(src, state, request)),
        Rule::Node(NodeRule::EmptyStatement) => {
            node_result(parse_empty_statement(src, state, request))
        }
        Rule::Node(NodeRule::SemicolonElement) => {
            node_result(parse_semicolon_element(src, state, request))
        }
        Rule::Node(NodeRule::RestBinding) => node_result(parse_rest_binding(src, state, request)),
        Rule::Node(NodeRule::RestParameter) => {
            node_result(parse_rest_parameter(src, state, request))
        }
        Rule::Node(NodeRule::JsdocAllType) => {
            node_result(parse_jsdoc_all_type(src, state, request))
        }
        Rule::Node(NodeRule::DefiniteAssignment) => {
            node_result(parse_definite_assignment(src, state, request))
        }
        Rule::Node(NodeRule::AssignmentOperator) => {
            node_result(parse_assignment_operator(src, state, request))
        }
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => secondary_rule(src, state, request, rule),
    }
}

fn secondary_rule(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    match rule {
        Rule::Terminator(kind) => terminator_rule(src, state, request, kind),
        Rule::Node(NodeRule::SingleParameter) => {
            node_result(parse_single_parameter(src, state, request))
        }
        Rule::Node(NodeRule::PropertyAccess) => {
            node_result(parse_property_access(src, state, request))
        }
        Rule::Node(NodeRule::ThisType) => node_result(parse_this_type(src, state, request)),
        Rule::Node(NodeRule::AsyncArrowHead) => {
            node_result(parse_async_arrow_head(src, state, request))
        }
        Rule::Node(NodeRule::KeywordType) => node_result(parse_keyword_type(src, state, request)),
        Rule::Node(NodeRule::ReadonlyModifier) => {
            at_result(parse_readonly_modifier(src, state, request))
        }
        Rule::Node(NodeRule::OptionalModifier) => {
            at_result(parse_optional_modifier(src, state, request))
        }
        Rule::Node(NodeRule::JsdocNamepathType) => {
            node_result(parse_jsdoc_namepath_type(src, state, request))
        }
        Rule::Node(NodeRule::LiteralType) => node_result(parse_literal_type(src, state, request)),
        Rule::Node(NodeRule::JsxOpeningFragment) => {
            node_result(parse_jsx_opening_fragment(src, state, request))
        }
        Rule::Node(NodeRule::JsxClosingFragment) => {
            node_result(parse_jsx_closing_fragment(src, state, request))
        }
        Rule::Node(NodeRule::JsxNamespacedName) => {
            node_result(parse_jsx_namespaced_name(src, state, request))
        }
        Rule::Node(NodeRule::JsxAttributeName) => {
            node_result(parse_jsx_attribute_name(src, state, request))
        }
        Rule::Items(ItemsRule::ModifierList) => {
            items_result(parse_modifier_list(src, state, request))
        }
        Rule::Node(NodeRule::Modifier) => node_result(parse_modifier(src, state, request)),
        Rule::Node(NodeRule::QualifiedName) => {
            node_result(parse_qualified_name(src, state, request))
        }
        Rule::Node(NodeRule::BreakStatement) => {
            node_result(parse_break_statement(src, state, request))
        }
        Rule::Node(NodeRule::ContinueStatement) => {
            node_result(parse_continue_statement(src, state, request))
        }
        Rule::Node(NodeRule::DebuggerStatement) => {
            node_result(parse_debugger_statement(src, state, request))
        }
        Rule::Node(NodeRule::JsxMemberName) => {
            node_result(parse_jsx_member_name(src, state, request))
        }
        Rule::Node(NodeRule::JsxTagName) => node_result(parse_jsx_tag_name(src, state, request)),
        Rule::Node(NodeRule::JsxClosingElement) => {
            node_result(parse_jsx_closing_element(src, state, request))
        }
        Rule::Node(NodeRule::EntityName) => at_result(parse_entity_name(src, state, request)),
        Rule::Node(_) | Rule::Items(_) | Rule::Delimited(_) | Rule::Access(_) | Rule::Chain(_) => {
            module_rule(src, state, request, rule)
        }
    }
}

fn module_rule(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    match rule {
        Rule::Node(NodeRule::NamedImports) => node_result(parse_named_imports(src, state, request)),
        Rule::Node(NodeRule::NamedExports) => node_result(parse_named_exports(src, state, request)),
        Rule::Node(NodeRule::NamedBindings) => {
            node_result(parse_named_bindings(src, state, request))
        }
        Rule::Node(NodeRule::ExportClause) => node_result(parse_export_clause(src, state, request)),
        Rule::Node(NodeRule::ImportClause) => node_result(parse_import_clause(src, state, request)),
        Rule::Node(NodeRule::ModuleExportName) => {
            node_result(parse_module_export_name(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceSegment) => {
            node_result(parse_namespace_segment(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceImport) => {
            node_result(parse_namespace_import(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceExport) => {
            node_result(parse_namespace_export(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceExportDeclaration) => {
            node_result(parse_namespace_export_declaration(src, state, request))
        }
        Rule::Node(NodeRule::ImportSpecifier) => {
            node_result(parse_import_specifier(src, state, request))
        }
        Rule::Node(NodeRule::ExportSpecifier) => {
            node_result(parse_export_specifier(src, state, request))
        }
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => unavailable(rule, request.depth),
    }
}

pub fn parse_optional(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Option<Value>, StageError> {
    match parse_rule(src, state, request, rule) {
        Ok(value) => Ok(Some(value)),
        Err(StageError::Parse(ParseError::Miss)) => Ok(None),
        Err(error) => Err(error),
    }
}

pub fn parse_choice(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    first: Rule,
    second: Rule,
) -> Result<Value, StageError> {
    match parse_optional(src, state, request, first)? {
        Some(value) => Ok(value),
        None => parse_rule(src, state, request, second),
    }
}

pub fn parse_negative(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<(), StageError> {
    let saved = state.log.checkpoint();
    let result = parse_rule(src, state, request, rule);
    state.log.rewind(saved);
    match result {
        Ok(_) => Err(StageError::Parse(ParseError::Miss)),
        Err(StageError::Parse(
            ParseError::Miss | ParseError::Lexical(_) | ParseError::SyntaxError { .. },
        )) => Ok(()),
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::{StageError, Value, parse_choice, parse_negative, parse_optional, parse_rule};
    use crate::full::{Context, Insertion, Parser, Request, Terminator};
    use crate::parser::rule::{AccessRule, ChainRule, DelimitedRule, ItemsRule, NodeRule, Rule};
    use crate::{Mode, ParseError, TerminatorRule};

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn unfinished_entries_preserve_the_precise_rule_through_retries() {
        let mut state = Parser::empty(Mode::Tsx);
        let pending = Rule::Node(NodeRule::ClassDeclaration);
        let property = Rule::Node(NodeRule::PropertyIdentifier);
        let req = request(1);
        let src = b"class";
        assert!(matches!(
            parse_choice(src, &mut state, req, pending, property),
            Err(StageError::Pending(Rule::Node(NodeRule::ClassDeclaration)))
        ));
        assert!(matches!(
            parse_optional(src, &mut state, req, pending),
            Err(StageError::Pending(Rule::Node(NodeRule::ClassDeclaration)))
        ));
        assert!(matches!(
            parse_negative(src, &mut state, req, pending),
            Err(StageError::Pending(Rule::Node(NodeRule::ClassDeclaration)))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let binding = Rule::Node(NodeRule::BindingIdentifier);
        assert!(matches!(
            parse_choice(src, &mut state, req, binding, property),
            Ok(Value::Node(_))
        ));
        assert!(matches!(
            parse_negative(src, &mut state, req, property),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert!(parse_negative(b"/*", &mut state, req, binding).is_ok());
        assert_eq!(state.log.checkpoint(), 1);
    }

    #[test]
    fn terminators_keep_their_result_kind_and_lookahead_restores_the_trace() {
        let mut state = Parser::empty(Mode::Ts);
        let rule = Rule::Terminator(TerminatorRule::Terminator);
        assert!(matches!(
            parse_rule(b";", &mut state, request(0), rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            parse_rule(b"\nx", &mut state, request(2), rule),
            Ok(Value::Terminator(Terminator::Inserted(
                0,
                Insertion::LineBreak
            )))
        ));
        assert!(matches!(
            parse_negative(b";", &mut state, request(1), rule),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn zero_depth_precedes_pending_for_unavailable_rules() {
        let mut state = Parser::empty(Mode::Ts);
        for rule in [
            Rule::Node(NodeRule::Expression),
            Rule::Items(ItemsRule::File),
            Rule::Delimited(DelimitedRule::Arguments),
            Rule::Access(AccessRule::OptionalSuffix),
            Rule::Chain(ChainRule::OptionalChain),
        ] {
            assert!(matches!(
                parse_rule(b"x", &mut state, request(1), rule),
                Err(StageError::Pending(_))
            ));
            assert!(matches!(
                parse_negative(b"x", &mut state, request(0), rule),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        assert_eq!(state.log.checkpoint(), 0);
    }
}
