use super::full::{Parser, Request, StageError, Value, probe_incremental};
use crate::{AccessRule, ChainRule, DelimitedRule, ItemsRule, NodeRule, Rule};

type Reply = Result<Value, StageError>;

pub fn parse_accessor_signature(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AccessorSignature))
}

pub fn parse_additive(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Additive))
}

pub fn parse_ambient_module(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AmbientModule))
}

pub fn parse_annotation(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Annotation))
}

pub fn parse_argument(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Argument))
}

pub fn parse_arguments(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::Arguments))
}

pub fn parse_array_binding_pattern(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ArrayBindingPattern))
}

pub fn parse_array_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ArrayElement))
}

pub fn parse_array_elements(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::ArrayElements))
}

pub fn parse_array_literal(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ArrayLiteral))
}

pub fn parse_arrow_function(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ArrowFunction))
}

pub fn parse_assert_clause(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AssertClause))
}

pub fn parse_asserts_predicate(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AssertsPredicate))
}

pub fn parse_assignment_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AssignmentExpression))
}

pub fn parse_attribute_entry(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AttributeEntry))
}

pub fn parse_auto_accessor(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AutoAccessor))
}

pub fn parse_await_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AwaitExpression))
}

pub fn parse_await_using_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::AwaitUsingDeclaration))
}

pub fn parse_binding_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::BindingElement))
}

pub fn parse_binding_name(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::BindingName))
}

pub fn parse_binding_property(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::BindingProperty))
}

pub fn parse_bitwise_and(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::BitwiseAnd))
}

pub fn parse_bitwise_or(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::BitwiseOr))
}

pub fn parse_bitwise_xor(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::BitwiseXor))
}

pub fn parse_block(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Block))
}

pub fn parse_call_signature(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::CallSignature))
}

pub fn parse_case_block(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::CaseBlock))
}

pub fn parse_case_clause(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::CaseClause))
}

pub fn parse_catch_clause(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::CatchClause))
}

pub fn parse_class_body(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::ClassBody))
}

pub fn parse_class_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ClassDeclaration))
}

pub fn parse_class_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ClassElement))
}

pub fn parse_class_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ClassExpression))
}

pub fn parse_computed_name(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ComputedName))
}

pub fn parse_concise_body(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ConciseBody))
}

pub fn parse_conditional_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ConditionalExpression))
}

pub fn parse_conditional_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ConditionalType))
}

pub fn parse_constructor_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ConstructorDeclaration))
}

pub fn parse_constructor_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ConstructorType))
}

pub fn parse_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Declaration))
}

pub fn parse_declaration_list(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::DeclarationList))
}

pub fn parse_decorator(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Decorator))
}

pub fn parse_decorator_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::DecoratorExpression))
}

pub fn parse_decorator_list(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::DecoratorList))
}

pub fn parse_default_clause(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::DefaultClause))
}

pub fn parse_do_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::DoStatement))
}

pub fn parse_element_access(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ElementAccess))
}

pub fn parse_enum_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::EnumDeclaration))
}

pub fn parse_enum_member(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::EnumMember))
}

pub fn parse_equality(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Equality))
}

pub fn parse_exponentiation_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExponentiationExpression))
}

pub fn parse_export_assignment(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExportAssignment))
}

pub fn parse_export_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExportDeclaration))
}

pub fn parse_export_default(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExportDefault))
}

pub fn parse_exported_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExportedDeclaration))
}

pub fn parse_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Expression))
}

pub fn parse_expression_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExpressionStatement))
}

pub fn parse_external_module_reference(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ExternalModuleReference))
}

pub fn parse_file(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::File))
}

pub fn parse_finally_clause(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::FinallyClause))
}

pub fn parse_for_binding(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ForBinding))
}

pub fn parse_for_init(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ForInit))
}

pub fn parse_for_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ForStatement))
}

pub fn parse_function_body(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::FunctionBody))
}

pub fn parse_function_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::FunctionDeclaration))
}

pub fn parse_function_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::FunctionExpression))
}

pub fn parse_function_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::FunctionType))
}

pub fn parse_generic_arrow_head(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::GenericArrowHead))
}

pub fn parse_get_accessor(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::GetAccessor))
}

pub fn parse_global_augmentation(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::GlobalAugmentation))
}

pub fn parse_heritage_clause(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::HeritageClause))
}

pub fn parse_heritage_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::HeritageElement))
}

pub fn parse_if_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::IfStatement))
}

pub fn parse_import_attributes(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ImportAttributes))
}

pub fn parse_import_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ImportDeclaration))
}

pub fn parse_import_equals_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ImportEqualsDeclaration))
}

pub fn parse_import_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ImportType))
}

pub fn parse_import_type_attributes(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ImportTypeAttributes))
}

pub fn parse_import_type_body(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ImportTypeBody))
}

pub fn parse_index_parameters(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::IndexParameters))
}

pub fn parse_index_signature(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::IndexSignature))
}

pub fn parse_infer_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::InferType))
}

pub fn parse_initializer(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Initializer))
}

pub fn parse_interface_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::InterfaceDeclaration))
}

pub fn parse_intersection_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::IntersectionType))
}

pub fn parse_iteration_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::IterationStatement))
}

pub fn parse_jsdoc_function_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsdocFunctionType))
}

pub fn parse_jsdoc_non_nullable_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsdocNonNullableType))
}

pub fn parse_jsdoc_parameter(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsdocParameter))
}

pub fn parse_jsdoc_parameter_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsdocParameterType))
}

pub fn parse_jsdoc_parameters(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::JsdocParameters))
}

pub fn parse_jsdoc_question_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsdocQuestionType))
}

pub fn parse_jsx_attribute(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxAttribute))
}

pub fn parse_jsx_attribute_value(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxAttributeValue))
}

pub fn parse_jsx_attributes(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxAttributes))
}

pub fn parse_jsx_child(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxChild))
}

pub fn parse_jsx_children(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::JsxChildren))
}

pub fn parse_jsx_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxElement))
}

pub fn parse_jsx_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxExpression))
}

pub fn parse_jsx_fragment(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxFragment))
}

pub fn parse_jsx_opening_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxOpeningElement))
}

pub fn parse_jsx_self_closing_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxSelfClosingElement))
}

pub fn parse_jsx_spread_attribute(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxSpreadAttribute))
}

pub fn parse_jsx_spread_child(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::JsxSpreadChild))
}

pub fn parse_labelled_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::LabelledStatement))
}

pub fn parse_left_hand_side(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::LeftHandSide))
}

pub fn parse_logical_and(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::LogicalAnd))
}

pub fn parse_logical_or(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::LogicalOr))
}

pub fn parse_mapped_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::MappedType))
}

pub fn parse_mapped_type_parameter(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::MappedTypeParameter))
}

pub fn parse_member_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::MemberExpression))
}

pub fn parse_method_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::MethodDeclaration))
}

pub fn parse_module_attributes(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ModuleAttributes))
}

pub fn parse_module_block(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ModuleBlock))
}

pub fn parse_module_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ModuleDeclaration))
}

pub fn parse_module_reference(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ModuleReference))
}

pub fn parse_module_specifier(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ModuleSpecifier))
}

pub fn parse_multiplicative(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Multiplicative))
}

pub fn parse_named_signature(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::NamedSignature))
}

pub fn parse_named_tuple_member(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::NamedTupleMember))
}

pub fn parse_namespace_body(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::NamespaceBody))
}

pub fn parse_new_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::NewExpression))
}

pub fn parse_object_binding_pattern(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ObjectBindingPattern))
}

pub fn parse_object_literal(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ObjectLiteral))
}

pub fn parse_optional_chain(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Chain(ChainRule::OptionalChain))
}

pub fn parse_optional_suffix(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Access(AccessRule::OptionalSuffix))
}

pub fn parse_optional_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::OptionalType))
}

pub fn parse_parameter(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Parameter))
}

pub fn parse_parameter_list(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::ParameterList))
}

pub fn parse_parenthesized_head(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::ParenthesizedHead))
}

pub fn parse_parenthesized_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ParenthesizedType))
}

pub fn parse_postfix_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::PostfixType))
}

pub fn parse_primary_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::PrimaryExpression))
}

pub fn parse_primary_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::PrimaryType))
}

pub fn parse_property(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Property))
}

pub fn parse_property_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::PropertyDeclaration))
}

pub fn parse_property_list(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::PropertyList))
}

pub fn parse_property_name(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::PropertyName))
}

pub fn parse_relational(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Relational))
}

pub fn parse_remap(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Remap))
}

pub fn parse_rest_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::RestType))
}

pub fn parse_return_annotation(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ReturnAnnotation))
}

pub fn parse_return_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ReturnStatement))
}

pub fn parse_set_accessor(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::SetAccessor))
}

pub fn parse_shift(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Shift))
}

pub fn parse_signature_return(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::SignatureReturn))
}

pub fn parse_spread_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::SpreadElement))
}

pub fn parse_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Statement))
}

pub fn parse_statement_list(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::StatementList))
}

pub fn parse_statement_list_item(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::StatementListItem))
}

pub fn parse_static_block(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::StaticBlock))
}

pub fn parse_switch_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::SwitchStatement))
}

pub fn parse_tagged_template(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TaggedTemplate))
}

pub fn parse_tagged_template_span(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TaggedTemplateSpan))
}

pub fn parse_template_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TemplateExpression))
}

pub fn parse_template_literal_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TemplateLiteralType))
}

pub fn parse_template_span(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TemplateSpan))
}

pub fn parse_template_type_span(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TemplateTypeSpan))
}

pub fn parse_this_parameter(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ThisParameter))
}

pub fn parse_throw_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::ThrowStatement))
}

pub fn parse_try_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TryStatement))
}

pub fn parse_tuple_element(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TupleElement))
}

pub fn parse_tuple_element_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TupleElementType))
}

pub fn parse_tuple_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TupleType))
}

pub fn parse_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::Type))
}

pub fn parse_type_alias_body(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeAliasBody))
}

pub fn parse_type_alias_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeAliasDeclaration))
}

pub fn parse_type_argument(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeArgument))
}

pub fn parse_type_arguments(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::TypeArguments))
}

pub fn parse_type_arguments_in_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(
        src,
        s,
        q,
        Rule::Delimited(DelimitedRule::TypeArgumentsInExpression),
    )
}

pub fn parse_type_assertion(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeAssertion))
}

pub fn parse_type_literal(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeLiteral))
}

pub fn parse_type_member(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeMember))
}

pub fn parse_type_member_list(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Items(ItemsRule::TypeMemberList))
}

pub fn parse_type_operator(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeOperator))
}

pub fn parse_type_or_predicate(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeOrPredicate))
}

pub fn parse_type_parameter(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeParameter))
}

pub fn parse_type_parameters(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Delimited(DelimitedRule::TypeParameters))
}

pub fn parse_type_predicate(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypePredicate))
}

pub fn parse_type_query(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeQuery))
}

pub fn parse_type_reference(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::TypeReference))
}

pub fn parse_unary_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::UnaryExpression))
}

pub fn parse_union_type(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::UnionType))
}

pub fn parse_update_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::UpdateExpression))
}

pub fn parse_using_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::UsingDeclaration))
}

pub fn parse_variable_declaration(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::VariableDeclaration))
}

pub fn parse_variable_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::VariableStatement))
}

pub fn parse_while_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::WhileStatement))
}

pub fn parse_with_statement(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::WithStatement))
}

pub fn parse_yield_expression(src: &[u8], s: &mut Parser, q: Request) -> Reply {
    probe_incremental(src, s, q, Rule::Node(NodeRule::YieldExpression))
}

#[cfg(test)]
mod tests {
    use super::{Parser, Reply, Request, StageError};
    use crate::{Mode, ParseError, full::Context};

    fn exercise(parse: fn(&[u8], &mut Parser, Request) -> Reply) {
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            let mut q = Request {
                pos: 0,
                depth: 0,
                context: Context::root(),
            };
            assert!(matches!(
                parse(b"", &mut s, q),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            q.depth = 3;
            assert!(!matches!(
                parse(b"x", &mut s, q),
                Err(StageError::Pending(_))
            ));
        }
    }

    #[test]
    fn entries_from_accessor_signature() {
        exercise(super::parse_accessor_signature);
        exercise(super::parse_additive);
        exercise(super::parse_ambient_module);
        exercise(super::parse_annotation);
        exercise(super::parse_argument);
        exercise(super::parse_arguments);
        exercise(super::parse_array_binding_pattern);
        exercise(super::parse_array_element);
        exercise(super::parse_array_elements);
        exercise(super::parse_array_literal);
        exercise(super::parse_arrow_function);
        exercise(super::parse_assert_clause);
        exercise(super::parse_asserts_predicate);
        exercise(super::parse_assignment_expression);
        exercise(super::parse_attribute_entry);
        exercise(super::parse_auto_accessor);
        exercise(super::parse_await_expression);
        exercise(super::parse_await_using_declaration);
        exercise(super::parse_binding_element);
        exercise(super::parse_binding_name);
        exercise(super::parse_binding_property);
        exercise(super::parse_bitwise_and);
        exercise(super::parse_bitwise_or);
        exercise(super::parse_bitwise_xor);
        exercise(super::parse_block);
        exercise(super::parse_call_signature);
        exercise(super::parse_case_block);
        exercise(super::parse_case_clause);
        exercise(super::parse_catch_clause);
        exercise(super::parse_class_body);
        exercise(super::parse_class_declaration);
        exercise(super::parse_class_element);
    }

    #[test]
    fn entries_from_class_expression() {
        exercise(super::parse_class_expression);
        exercise(super::parse_computed_name);
        exercise(super::parse_concise_body);
        exercise(super::parse_conditional_expression);
        exercise(super::parse_conditional_type);
        exercise(super::parse_constructor_declaration);
        exercise(super::parse_constructor_type);
        exercise(super::parse_declaration);
        exercise(super::parse_declaration_list);
        exercise(super::parse_decorator);
        exercise(super::parse_decorator_expression);
        exercise(super::parse_decorator_list);
        exercise(super::parse_default_clause);
        exercise(super::parse_do_statement);
        exercise(super::parse_element_access);
        exercise(super::parse_enum_declaration);
        exercise(super::parse_enum_member);
        exercise(super::parse_equality);
        exercise(super::parse_exponentiation_expression);
        exercise(super::parse_export_assignment);
        exercise(super::parse_export_declaration);
        exercise(super::parse_export_default);
        exercise(super::parse_exported_declaration);
        exercise(super::parse_expression);
        exercise(super::parse_expression_statement);
        exercise(super::parse_external_module_reference);
        exercise(super::parse_file);
        exercise(super::parse_finally_clause);
        exercise(super::parse_for_binding);
        exercise(super::parse_for_init);
        exercise(super::parse_for_statement);
        exercise(super::parse_function_body);
    }

    #[test]
    fn entries_from_function_declaration() {
        exercise(super::parse_function_declaration);
        exercise(super::parse_function_expression);
        exercise(super::parse_function_type);
        exercise(super::parse_generic_arrow_head);
        exercise(super::parse_get_accessor);
        exercise(super::parse_global_augmentation);
        exercise(super::parse_heritage_clause);
        exercise(super::parse_heritage_element);
        exercise(super::parse_if_statement);
        exercise(super::parse_import_attributes);
        exercise(super::parse_import_declaration);
        exercise(super::parse_import_equals_declaration);
        exercise(super::parse_import_type);
        exercise(super::parse_import_type_attributes);
        exercise(super::parse_import_type_body);
        exercise(super::parse_index_parameters);
        exercise(super::parse_index_signature);
        exercise(super::parse_infer_type);
        exercise(super::parse_initializer);
        exercise(super::parse_interface_declaration);
        exercise(super::parse_intersection_type);
        exercise(super::parse_iteration_statement);
        exercise(super::parse_jsdoc_function_type);
        exercise(super::parse_jsdoc_non_nullable_type);
        exercise(super::parse_jsdoc_parameter);
        exercise(super::parse_jsdoc_parameter_type);
        exercise(super::parse_jsdoc_parameters);
        exercise(super::parse_jsdoc_question_type);
        exercise(super::parse_jsx_attribute);
        exercise(super::parse_jsx_attribute_value);
        exercise(super::parse_jsx_attributes);
        exercise(super::parse_jsx_child);
    }

    #[test]
    fn entries_from_jsx_children() {
        exercise(super::parse_jsx_children);
        exercise(super::parse_jsx_element);
        exercise(super::parse_jsx_expression);
        exercise(super::parse_jsx_fragment);
        exercise(super::parse_jsx_opening_element);
        exercise(super::parse_jsx_self_closing_element);
        exercise(super::parse_jsx_spread_attribute);
        exercise(super::parse_jsx_spread_child);
        exercise(super::parse_labelled_statement);
        exercise(super::parse_left_hand_side);
        exercise(super::parse_logical_and);
        exercise(super::parse_logical_or);
        exercise(super::parse_mapped_type);
        exercise(super::parse_mapped_type_parameter);
        exercise(super::parse_member_expression);
        exercise(super::parse_method_declaration);
        exercise(super::parse_module_attributes);
        exercise(super::parse_module_block);
        exercise(super::parse_module_declaration);
        exercise(super::parse_module_reference);
        exercise(super::parse_module_specifier);
        exercise(super::parse_multiplicative);
        exercise(super::parse_named_signature);
        exercise(super::parse_named_tuple_member);
        exercise(super::parse_namespace_body);
        exercise(super::parse_new_expression);
        exercise(super::parse_object_binding_pattern);
        exercise(super::parse_object_literal);
        exercise(super::parse_optional_chain);
        exercise(super::parse_optional_suffix);
        exercise(super::parse_optional_type);
        exercise(super::parse_parameter);
    }

    #[test]
    fn entries_from_parameter_list() {
        exercise(super::parse_parameter_list);
        exercise(super::parse_parenthesized_head);
        exercise(super::parse_parenthesized_type);
        exercise(super::parse_postfix_type);
        exercise(super::parse_primary_expression);
        exercise(super::parse_primary_type);
        exercise(super::parse_property);
        exercise(super::parse_property_declaration);
        exercise(super::parse_property_list);
        exercise(super::parse_property_name);
        exercise(super::parse_relational);
        exercise(super::parse_remap);
        exercise(super::parse_rest_type);
        exercise(super::parse_return_annotation);
        exercise(super::parse_return_statement);
        exercise(super::parse_set_accessor);
        exercise(super::parse_shift);
        exercise(super::parse_signature_return);
        exercise(super::parse_spread_element);
        exercise(super::parse_statement);
        exercise(super::parse_statement_list);
        exercise(super::parse_statement_list_item);
        exercise(super::parse_static_block);
        exercise(super::parse_switch_statement);
        exercise(super::parse_tagged_template);
        exercise(super::parse_tagged_template_span);
        exercise(super::parse_template_expression);
        exercise(super::parse_template_literal_type);
        exercise(super::parse_template_span);
        exercise(super::parse_template_type_span);
        exercise(super::parse_this_parameter);
        exercise(super::parse_throw_statement);
    }

    #[test]
    fn entries_from_try_statement() {
        exercise(super::parse_try_statement);
        exercise(super::parse_tuple_element);
        exercise(super::parse_tuple_element_type);
        exercise(super::parse_tuple_type);
        exercise(super::parse_type);
        exercise(super::parse_type_alias_body);
        exercise(super::parse_type_alias_declaration);
        exercise(super::parse_type_argument);
        exercise(super::parse_type_arguments);
        exercise(super::parse_type_arguments_in_expression);
        exercise(super::parse_type_assertion);
        exercise(super::parse_type_literal);
        exercise(super::parse_type_member);
        exercise(super::parse_type_member_list);
        exercise(super::parse_type_operator);
        exercise(super::parse_type_or_predicate);
        exercise(super::parse_type_parameter);
        exercise(super::parse_type_parameters);
        exercise(super::parse_type_predicate);
        exercise(super::parse_type_query);
        exercise(super::parse_type_reference);
        exercise(super::parse_unary_expression);
        exercise(super::parse_union_type);
        exercise(super::parse_update_expression);
        exercise(super::parse_using_declaration);
        exercise(super::parse_variable_declaration);
        exercise(super::parse_variable_statement);
        exercise(super::parse_while_statement);
        exercise(super::parse_with_statement);
        exercise(super::parse_yield_expression);
    }
}
