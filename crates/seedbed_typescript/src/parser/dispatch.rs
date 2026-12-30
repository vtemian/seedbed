use crate::error::ParseError;
use crate::parser::clause::{read_export_clause, read_import_clause, read_named_bindings};
use crate::parser::entity::read_entity_name;
use crate::parser::export_namespace::read_namespace_export_declaration;
use crate::parser::full::{Chain, Items, Parsed, Parser, Request, Suffix};
use crate::parser::jsdoc_path::read_jsdoc_namepath_type;
use crate::parser::jsx_delimiter::{read_jsx_closing_fragment, read_jsx_opening_fragment};
use crate::parser::jsx_member::{
    read_jsx_closing_element, read_jsx_member_name, read_jsx_tag_name,
};
use crate::parser::jsx_word::{read_jsx_attribute_name, read_jsx_namespaced_name};
use crate::parser::jump::{read_break_statement, read_continue_statement, read_debugger_statement};
use crate::parser::keyword_head::{
    read_identifier_or_keyword, read_import_head, read_meta_property, read_super_expression,
};
use crate::parser::literal_type::read_literal_type;
use crate::parser::modifier::read_modifier;
use crate::parser::modifier_list::read_modifier_list;
use crate::parser::named::{
    read_module_export_name, read_namespace_segment, read_property_access, read_single_parameter,
};
use crate::parser::named_list::{read_named_exports, read_named_imports};
use crate::parser::namespace_word::{read_namespace_export, read_namespace_import};
use crate::parser::primary::{
    read_binding_identifier, read_identifier_reference, read_label_identifier, read_literal,
    read_private_name, read_property_identifier, read_super_keyword, read_this_expression,
};
use crate::parser::punctuation::{
    read_assignment_operator, read_definite_assignment, read_empty_statement, read_jsdoc_all_type,
    read_rest_binding, read_rest_parameter, read_semicolon_element,
};
use crate::parser::qualified::read_qualified_name;
use crate::parser::reader::Input;
use crate::parser::rule::{ItemsRule, NodeRule, Rule, TerminatorRule};
use crate::parser::signed::{read_optional_modifier, read_readonly_modifier};
use crate::parser::specifier::{read_export_specifier, read_import_specifier};
use crate::parser::terminator::{
    Terminator, read_automatic_semicolon, read_do_while_terminator, read_for_separator,
    read_terminator, read_type_member_terminator,
};
use crate::parser::type_word::{read_async_arrow_head, read_keyword_type, read_this_type};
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
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    rule: TerminatorRule,
) -> Result<Value, StageError> {
    match rule {
        TerminatorRule::AutomaticSemicolon => {
            terminator_result(read_automatic_semicolon(src, state, request))
        }
        TerminatorRule::DoWhileTerminator => {
            terminator_result(read_do_while_terminator(src, state, request))
        }
        TerminatorRule::ForSeparator => terminator_result(read_for_separator(src, state, request)),
        TerminatorRule::Terminator => terminator_result(read_terminator(src, state, request)),
        TerminatorRule::TypeMemberTerminator => {
            terminator_result(read_type_member_terminator(src, state, request))
        }
    }
}

pub(super) fn read_rule(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    match rule {
        Rule::Node(NodeRule::BindingIdentifier) => {
            node_result(read_binding_identifier(src, state, request))
        }
        Rule::Node(NodeRule::PropertyIdentifier) => {
            node_result(read_property_identifier(src, state, request))
        }
        Rule::Node(NodeRule::IdentifierReference) => {
            node_result(read_identifier_reference(src, state, request))
        }
        Rule::Node(NodeRule::LabelIdentifier) => {
            node_result(read_label_identifier(src, state, request))
        }
        Rule::Node(NodeRule::ThisExpression) => {
            node_result(read_this_expression(src, state, request))
        }
        Rule::Node(NodeRule::SuperKeyword) => node_result(read_super_keyword(src, state, request)),
        Rule::Node(NodeRule::PrivateName) => node_result(read_private_name(src, state, request)),
        Rule::Node(NodeRule::Literal) => node_result(read_literal(src, state, request)),
        Rule::Node(NodeRule::SuperExpression) => {
            node_result(read_super_expression(src, state, request))
        }
        Rule::Node(NodeRule::ImportHead) => node_result(read_import_head(src, state, request)),
        Rule::Node(NodeRule::IdentifierOrKeyword) => {
            node_result(read_identifier_or_keyword(src, state, request))
        }
        Rule::Node(NodeRule::MetaProperty) => node_result(read_meta_property(src, state, request)),
        Rule::Node(NodeRule::EmptyStatement) => {
            node_result(read_empty_statement(src, state, request))
        }
        Rule::Node(NodeRule::SemicolonElement) => {
            node_result(read_semicolon_element(src, state, request))
        }
        Rule::Node(NodeRule::RestBinding) => node_result(read_rest_binding(src, state, request)),
        Rule::Node(NodeRule::RestParameter) => {
            node_result(read_rest_parameter(src, state, request))
        }
        Rule::Node(NodeRule::JsdocAllType) => node_result(read_jsdoc_all_type(src, state, request)),
        Rule::Node(NodeRule::DefiniteAssignment) => {
            node_result(read_definite_assignment(src, state, request))
        }
        Rule::Node(NodeRule::AssignmentOperator) => {
            node_result(read_assignment_operator(src, state, request))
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
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    match rule {
        Rule::Terminator(kind) => terminator_rule(src, state, request, kind),
        Rule::Node(NodeRule::SingleParameter) => {
            node_result(read_single_parameter(src, state, request))
        }
        Rule::Node(NodeRule::PropertyAccess) => {
            node_result(read_property_access(src, state, request))
        }
        Rule::Node(NodeRule::ThisType) => node_result(read_this_type(src, state, request)),
        Rule::Node(NodeRule::AsyncArrowHead) => {
            node_result(read_async_arrow_head(src, state, request))
        }
        Rule::Node(NodeRule::KeywordType) => node_result(read_keyword_type(src, state, request)),
        Rule::Node(NodeRule::ReadonlyModifier) => {
            at_result(read_readonly_modifier(src, state, request))
        }
        Rule::Node(NodeRule::OptionalModifier) => {
            at_result(read_optional_modifier(src, state, request))
        }
        Rule::Node(NodeRule::JsdocNamepathType) => {
            node_result(read_jsdoc_namepath_type(src, state, request))
        }
        Rule::Node(NodeRule::LiteralType) => node_result(read_literal_type(src, state, request)),
        Rule::Node(NodeRule::JsxOpeningFragment) => {
            node_result(read_jsx_opening_fragment(src, state, request))
        }
        Rule::Node(NodeRule::JsxClosingFragment) => {
            node_result(read_jsx_closing_fragment(src, state, request))
        }
        Rule::Node(NodeRule::JsxNamespacedName) => {
            node_result(read_jsx_namespaced_name(src, state, request))
        }
        Rule::Node(NodeRule::JsxAttributeName) => {
            node_result(read_jsx_attribute_name(src, state, request))
        }
        Rule::Items(ItemsRule::ModifierList) => {
            items_result(read_modifier_list(src, state, request))
        }
        Rule::Node(NodeRule::Modifier) => node_result(read_modifier(src, state, request)),
        Rule::Node(NodeRule::QualifiedName) => {
            node_result(read_qualified_name(src, state, request))
        }
        Rule::Node(NodeRule::BreakStatement) => {
            node_result(read_break_statement(src, state, request))
        }
        Rule::Node(NodeRule::ContinueStatement) => {
            node_result(read_continue_statement(src, state, request))
        }
        Rule::Node(NodeRule::DebuggerStatement) => {
            node_result(read_debugger_statement(src, state, request))
        }
        Rule::Node(NodeRule::JsxMemberName) => {
            node_result(read_jsx_member_name(src, state, request))
        }
        Rule::Node(NodeRule::JsxTagName) => node_result(read_jsx_tag_name(src, state, request)),
        Rule::Node(NodeRule::JsxClosingElement) => {
            node_result(read_jsx_closing_element(src, state, request))
        }
        Rule::Node(NodeRule::EntityName) => at_result(read_entity_name(src, state, request)),
        Rule::Node(_) | Rule::Items(_) | Rule::Delimited(_) | Rule::Access(_) | Rule::Chain(_) => {
            module_rule(src, state, request, rule)
        }
    }
}

fn module_rule(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    match rule {
        Rule::Node(NodeRule::NamedImports) => node_result(read_named_imports(src, state, request)),
        Rule::Node(NodeRule::NamedExports) => node_result(read_named_exports(src, state, request)),
        Rule::Node(NodeRule::NamedBindings) => {
            node_result(read_named_bindings(src, state, request))
        }
        Rule::Node(NodeRule::ExportClause) => node_result(read_export_clause(src, state, request)),
        Rule::Node(NodeRule::ImportClause) => node_result(read_import_clause(src, state, request)),
        Rule::Node(NodeRule::ModuleExportName) => {
            node_result(read_module_export_name(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceSegment) => {
            node_result(read_namespace_segment(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceImport) => {
            node_result(read_namespace_import(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceExport) => {
            node_result(read_namespace_export(src, state, request))
        }
        Rule::Node(NodeRule::NamespaceExportDeclaration) => {
            node_result(read_namespace_export_declaration(src, state, request))
        }
        Rule::Node(NodeRule::ImportSpecifier) => {
            node_result(read_import_specifier(src, state, request))
        }
        Rule::Node(NodeRule::ExportSpecifier) => {
            node_result(read_export_specifier(src, state, request))
        }
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => unavailable(rule, request.depth),
    }
}

pub fn parse_rule(
    src: &[u8],
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Result<Value, StageError> {
    read_rule(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
        rule,
    )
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

    fn active(src: &[u8]) -> super::Input<'_, '_> {
        super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        }
    }

    #[test]
    fn rule_keeps_the_logical_reader_only_for_the_active_call() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(1);
            q.pos = 1;
            let src = b"x\n* value\n* ;";
            let rule = Rule::Node(NodeRule::BindingIdentifier);
            let Ok(Value::Node(name)) = super::read_rule(active(src), &mut state, q, rule) else {
                panic!("expected a name after the prefix")
            };
            assert_eq!((name.span.start, name.span.stop), (4, 9));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(state.log.token(0).unwrap().preceding_line_break());
            assert!(matches!(
                parse_rule(src, &mut state, q, rule),
                Err(StageError::Parse(ParseError::Miss))
            ));
            assert_eq!(state.log.checkpoint(), 1);
            let semi = Rule::Terminator(TerminatorRule::Terminator);
            q.pos = name.span.stop;
            let Ok(Value::Terminator(Terminator::Written(span))) =
                super::read_rule(active(src), &mut state, q, semi)
            else {
                panic!("expected a written semicolon")
            };
            assert_eq!((span.start, span.stop), (12, 13));
            assert_eq!(state.log.checkpoint(), 2);
        }
    }

    #[test]
    fn active_dispatch_preserves_item_and_cursor_results() {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut state = Parser::empty(mode);
            let mut q = request(2);
            q.pos = 1;
            let list = Rule::Items(ItemsRule::ModifierList);
            let Ok(Value::Items(mods)) =
                super::read_rule(active(b"x\n* public y"), &mut state, q, list)
            else {
                panic!("expected modifiers")
            };
            assert_eq!((mods.span.start, mods.span.stop), (1, 10));
            assert_eq!(mods.values.len(), 1);
            assert_eq!(state.log.checkpoint(), 1);
            let mut state = Parser::empty(mode);
            q.depth = 4;
            let name = Rule::Node(NodeRule::EntityName);
            let Ok(Value::At(node, cursor)) =
                super::read_rule(active(b"x\n* A.B\n* .<T>"), &mut state, q, name)
            else {
                panic!("expected a qualified name and a consumed dot")
            };
            assert_eq!((node.span.start, node.span.stop, cursor), (4, 7, 11));
            assert_eq!(state.log.checkpoint(), 4);
        }
    }

    #[test]
    fn active_unavailable_rule_observes_depth_before_suspension() {
        let mut state = Parser::empty(Mode::Ts);
        let src = active(b"x\n* T");
        let rule = Rule::Node(NodeRule::JsdocParameterType);
        let mut q = request(0);
        q.pos = 1;
        assert!(matches!(
            super::read_rule(src, &mut state, q, rule),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        q.depth = 1;
        assert!(matches!(
            super::read_rule(src, &mut state, q, rule),
            Err(StageError::Pending(Rule::Node(
                NodeRule::JsdocParameterType
            )))
        ));
        assert_eq!(state.log.checkpoint(), 0);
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
