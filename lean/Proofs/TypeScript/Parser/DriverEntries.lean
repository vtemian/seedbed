import Proofs.TypeScript.Parser.DriverCallable

namespace seedbed_typescript

theorem parser.recursive.parse_accessor_signature_spec :
    parser.driver.EntrySpec .accessor_signature parser.recursive.parse_accessor_signature :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AccessorSignature) ctx hm hc h h32

theorem parser.recursive.parse_additive_spec :
    parser.driver.EntrySpec .additive parser.recursive.parse_additive :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Additive) ctx hm hc h h32

theorem parser.recursive.parse_ambient_module_spec :
    parser.driver.EntrySpec .ambient_module parser.recursive.parse_ambient_module :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AmbientModule) ctx hm hc h h32

theorem parser.recursive.parse_annotation_spec :
    parser.driver.EntrySpec .annotation parser.recursive.parse_annotation :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Annotation) ctx hm hc h h32

theorem parser.recursive.parse_argument_spec :
    parser.driver.EntrySpec .argument parser.recursive.parse_argument :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Argument) ctx hm hc h h32

theorem parser.recursive.parse_arguments_spec :
    parser.driver.EntrySpec .arguments parser.recursive.parse_arguments :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .Arguments) ctx hm hc h h32

theorem parser.recursive.parse_array_binding_pattern_spec :
    parser.driver.EntrySpec .array_binding_pattern parser.recursive.parse_array_binding_pattern :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ArrayBindingPattern) ctx hm hc h h32

theorem parser.recursive.parse_array_element_spec :
    parser.driver.EntrySpec .array_element parser.recursive.parse_array_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ArrayElement) ctx hm hc h h32

theorem parser.recursive.parse_array_elements_spec :
    parser.driver.EntrySpec .array_elements parser.recursive.parse_array_elements :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .ArrayElements) ctx hm hc h h32

theorem parser.recursive.parse_array_literal_spec :
    parser.driver.EntrySpec .array_literal parser.recursive.parse_array_literal :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ArrayLiteral) ctx hm hc h h32

theorem parser.recursive.parse_arrow_function_spec :
    parser.driver.EntrySpec .arrow_function parser.recursive.parse_arrow_function :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ArrowFunction) ctx hm hc h h32

theorem parser.recursive.parse_assert_clause_spec :
    parser.driver.EntrySpec .assert_clause parser.recursive.parse_assert_clause :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AssertClause) ctx hm hc h h32

theorem parser.recursive.parse_asserts_predicate_spec :
    parser.driver.EntrySpec .asserts_predicate parser.recursive.parse_asserts_predicate :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AssertsPredicate) ctx hm hc h h32

theorem parser.recursive.parse_assignment_expression_spec :
    parser.driver.EntrySpec .assignment_expression parser.recursive.parse_assignment_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AssignmentExpression) ctx hm hc h h32

theorem parser.recursive.parse_attribute_entry_spec :
    parser.driver.EntrySpec .attribute_entry parser.recursive.parse_attribute_entry :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AttributeEntry) ctx hm hc h h32

theorem parser.recursive.parse_auto_accessor_spec :
    parser.driver.EntrySpec .auto_accessor parser.recursive.parse_auto_accessor :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AutoAccessor) ctx hm hc h h32

theorem parser.recursive.parse_await_expression_spec :
    parser.driver.EntrySpec .await_expression parser.recursive.parse_await_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AwaitExpression) ctx hm hc h h32

theorem parser.recursive.parse_await_using_declaration_spec :
    parser.driver.EntrySpec .await_using_declaration parser.recursive.parse_await_using_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .AwaitUsingDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_binding_element_spec :
    parser.driver.EntrySpec .binding_element parser.recursive.parse_binding_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .BindingElement) ctx hm hc h h32

theorem parser.recursive.parse_binding_name_spec :
    parser.driver.EntrySpec .binding_name parser.recursive.parse_binding_name :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .BindingName) ctx hm hc h h32

theorem parser.recursive.parse_binding_property_spec :
    parser.driver.EntrySpec .binding_property parser.recursive.parse_binding_property :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .BindingProperty) ctx hm hc h h32

theorem parser.recursive.parse_bitwise_and_spec :
    parser.driver.EntrySpec .bitwise_and parser.recursive.parse_bitwise_and :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .BitwiseAnd) ctx hm hc h h32

theorem parser.recursive.parse_bitwise_or_spec :
    parser.driver.EntrySpec .bitwise_or parser.recursive.parse_bitwise_or :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .BitwiseOr) ctx hm hc h h32

theorem parser.recursive.parse_bitwise_xor_spec :
    parser.driver.EntrySpec .bitwise_xor parser.recursive.parse_bitwise_xor :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .BitwiseXor) ctx hm hc h h32

theorem parser.recursive.parse_block_spec :
    parser.driver.EntrySpec .block parser.recursive.parse_block :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Block) ctx hm hc h h32

theorem parser.recursive.parse_call_signature_spec :
    parser.driver.EntrySpec .call_signature parser.recursive.parse_call_signature :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .CallSignature) ctx hm hc h h32

theorem parser.recursive.parse_case_block_spec :
    parser.driver.EntrySpec .case_block parser.recursive.parse_case_block :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .CaseBlock) ctx hm hc h h32

theorem parser.recursive.parse_case_clause_spec :
    parser.driver.EntrySpec .case_clause parser.recursive.parse_case_clause :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .CaseClause) ctx hm hc h h32

theorem parser.recursive.parse_catch_clause_spec :
    parser.driver.EntrySpec .catch_clause parser.recursive.parse_catch_clause :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .CatchClause) ctx hm hc h h32

theorem parser.recursive.parse_class_body_spec :
    parser.driver.EntrySpec .class_body parser.recursive.parse_class_body :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .ClassBody) ctx hm hc h h32

theorem parser.recursive.parse_class_declaration_spec :
    parser.driver.EntrySpec .class_declaration parser.recursive.parse_class_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ClassDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_class_element_spec :
    parser.driver.EntrySpec .class_element parser.recursive.parse_class_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ClassElement) ctx hm hc h h32

theorem parser.recursive.parse_class_expression_spec :
    parser.driver.EntrySpec .class_expression parser.recursive.parse_class_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ClassExpression) ctx hm hc h h32

theorem parser.recursive.parse_computed_name_spec :
    parser.driver.EntrySpec .computed_name parser.recursive.parse_computed_name :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ComputedName) ctx hm hc h h32

theorem parser.recursive.parse_concise_body_spec :
    parser.driver.EntrySpec .concise_body parser.recursive.parse_concise_body :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ConciseBody) ctx hm hc h h32

theorem parser.recursive.parse_conditional_expression_spec :
    parser.driver.EntrySpec .conditional_expression parser.recursive.parse_conditional_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ConditionalExpression) ctx hm hc h h32

theorem parser.recursive.parse_conditional_type_spec :
    parser.driver.EntrySpec .conditional_type parser.recursive.parse_conditional_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ConditionalType) ctx hm hc h h32

theorem parser.recursive.parse_constructor_declaration_spec :
    parser.driver.EntrySpec .constructor_declaration parser.recursive.parse_constructor_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ConstructorDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_constructor_type_spec :
    parser.driver.EntrySpec .constructor_type parser.recursive.parse_constructor_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ConstructorType) ctx hm hc h h32

theorem parser.recursive.parse_declaration_spec :
    parser.driver.EntrySpec .declaration parser.recursive.parse_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Declaration) ctx hm hc h h32

theorem parser.recursive.parse_declaration_list_spec :
    parser.driver.EntrySpec .declaration_list parser.recursive.parse_declaration_list :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .DeclarationList) ctx hm hc h h32

theorem parser.recursive.parse_decorator_spec :
    parser.driver.EntrySpec .decorator parser.recursive.parse_decorator :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Decorator) ctx hm hc h h32

theorem parser.recursive.parse_decorator_expression_spec :
    parser.driver.EntrySpec .decorator_expression parser.recursive.parse_decorator_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .DecoratorExpression) ctx hm hc h h32

theorem parser.recursive.parse_decorator_list_spec :
    parser.driver.EntrySpec .decorator_list parser.recursive.parse_decorator_list :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .DecoratorList) ctx hm hc h h32

theorem parser.recursive.parse_default_clause_spec :
    parser.driver.EntrySpec .default_clause parser.recursive.parse_default_clause :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .DefaultClause) ctx hm hc h h32

theorem parser.recursive.parse_do_statement_spec :
    parser.driver.EntrySpec .do_statement parser.recursive.parse_do_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .DoStatement) ctx hm hc h h32

theorem parser.recursive.parse_element_access_spec :
    parser.driver.EntrySpec .element_access parser.recursive.parse_element_access :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ElementAccess) ctx hm hc h h32

theorem parser.recursive.parse_enum_declaration_spec :
    parser.driver.EntrySpec .enum_declaration parser.recursive.parse_enum_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .EnumDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_enum_member_spec :
    parser.driver.EntrySpec .enum_member parser.recursive.parse_enum_member :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .EnumMember) ctx hm hc h h32

theorem parser.recursive.parse_equality_spec :
    parser.driver.EntrySpec .equality parser.recursive.parse_equality :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Equality) ctx hm hc h h32

theorem parser.recursive.parse_exponentiation_expression_spec :
    parser.driver.EntrySpec .exponentiation_expression parser.recursive.parse_exponentiation_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExponentiationExpression) ctx hm hc h h32

theorem parser.recursive.parse_export_assignment_spec :
    parser.driver.EntrySpec .export_assignment parser.recursive.parse_export_assignment :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExportAssignment) ctx hm hc h h32

theorem parser.recursive.parse_export_declaration_spec :
    parser.driver.EntrySpec .export_declaration parser.recursive.parse_export_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExportDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_export_default_spec :
    parser.driver.EntrySpec .export_default parser.recursive.parse_export_default :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExportDefault) ctx hm hc h h32

theorem parser.recursive.parse_exported_declaration_spec :
    parser.driver.EntrySpec .exported_declaration parser.recursive.parse_exported_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExportedDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_expression_spec :
    parser.driver.EntrySpec .expression parser.recursive.parse_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Expression) ctx hm hc h h32

theorem parser.recursive.parse_expression_statement_spec :
    parser.driver.EntrySpec .expression_statement parser.recursive.parse_expression_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExpressionStatement) ctx hm hc h h32

theorem parser.recursive.parse_external_module_reference_spec :
    parser.driver.EntrySpec .external_module_reference parser.recursive.parse_external_module_reference :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ExternalModuleReference) ctx hm hc h h32

theorem parser.recursive.parse_file_spec :
    parser.driver.EntrySpec .file parser.recursive.parse_file :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .File) ctx hm hc h h32

theorem parser.recursive.parse_finally_clause_spec :
    parser.driver.EntrySpec .finally_clause parser.recursive.parse_finally_clause :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .FinallyClause) ctx hm hc h h32

theorem parser.recursive.parse_for_binding_spec :
    parser.driver.EntrySpec .for_binding parser.recursive.parse_for_binding :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ForBinding) ctx hm hc h h32

theorem parser.recursive.parse_for_init_spec :
    parser.driver.EntrySpec .for_init parser.recursive.parse_for_init :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ForInit) ctx hm hc h h32

theorem parser.recursive.parse_for_statement_spec :
    parser.driver.EntrySpec .for_statement parser.recursive.parse_for_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ForStatement) ctx hm hc h h32

theorem parser.recursive.parse_function_body_spec :
    parser.driver.EntrySpec .function_body parser.recursive.parse_function_body :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .FunctionBody) ctx hm hc h h32

theorem parser.recursive.parse_function_declaration_spec :
    parser.driver.EntrySpec .function_declaration parser.recursive.parse_function_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .FunctionDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_function_expression_spec :
    parser.driver.EntrySpec .function_expression parser.recursive.parse_function_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .FunctionExpression) ctx hm hc h h32

theorem parser.recursive.parse_function_type_spec :
    parser.driver.EntrySpec .function_type parser.recursive.parse_function_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .FunctionType) ctx hm hc h h32

theorem parser.recursive.parse_generic_arrow_head_spec :
    parser.driver.EntrySpec .generic_arrow_head parser.recursive.parse_generic_arrow_head :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .GenericArrowHead) ctx hm hc h h32

theorem parser.recursive.parse_get_accessor_spec :
    parser.driver.EntrySpec .get_accessor parser.recursive.parse_get_accessor :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .GetAccessor) ctx hm hc h h32

theorem parser.recursive.parse_global_augmentation_spec :
    parser.driver.EntrySpec .global_augmentation parser.recursive.parse_global_augmentation :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .GlobalAugmentation) ctx hm hc h h32

theorem parser.recursive.parse_heritage_clause_spec :
    parser.driver.EntrySpec .heritage_clause parser.recursive.parse_heritage_clause :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .HeritageClause) ctx hm hc h h32

theorem parser.recursive.parse_heritage_element_spec :
    parser.driver.EntrySpec .heritage_element parser.recursive.parse_heritage_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .HeritageElement) ctx hm hc h h32

theorem parser.recursive.parse_if_statement_spec :
    parser.driver.EntrySpec .if_statement parser.recursive.parse_if_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .IfStatement) ctx hm hc h h32

theorem parser.recursive.parse_import_attributes_spec :
    parser.driver.EntrySpec .import_attributes parser.recursive.parse_import_attributes :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ImportAttributes) ctx hm hc h h32

theorem parser.recursive.parse_import_declaration_spec :
    parser.driver.EntrySpec .import_declaration parser.recursive.parse_import_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ImportDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_import_equals_declaration_spec :
    parser.driver.EntrySpec .import_equals_declaration parser.recursive.parse_import_equals_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ImportEqualsDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_import_type_spec :
    parser.driver.EntrySpec .import_type parser.recursive.parse_import_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ImportType) ctx hm hc h h32

theorem parser.recursive.parse_import_type_attributes_spec :
    parser.driver.EntrySpec .import_type_attributes parser.recursive.parse_import_type_attributes :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ImportTypeAttributes) ctx hm hc h h32

theorem parser.recursive.parse_import_type_body_spec :
    parser.driver.EntrySpec .import_type_body parser.recursive.parse_import_type_body :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ImportTypeBody) ctx hm hc h h32

theorem parser.recursive.parse_index_parameters_spec :
    parser.driver.EntrySpec .index_parameters parser.recursive.parse_index_parameters :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .IndexParameters) ctx hm hc h h32

theorem parser.recursive.parse_index_signature_spec :
    parser.driver.EntrySpec .index_signature parser.recursive.parse_index_signature :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .IndexSignature) ctx hm hc h h32

theorem parser.recursive.parse_infer_type_spec :
    parser.driver.EntrySpec .infer_type parser.recursive.parse_infer_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .InferType) ctx hm hc h h32

theorem parser.recursive.parse_initializer_spec :
    parser.driver.EntrySpec .initializer parser.recursive.parse_initializer :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Initializer) ctx hm hc h h32

theorem parser.recursive.parse_interface_declaration_spec :
    parser.driver.EntrySpec .interface_declaration parser.recursive.parse_interface_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .InterfaceDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_intersection_type_spec :
    parser.driver.EntrySpec .intersection_type parser.recursive.parse_intersection_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .IntersectionType) ctx hm hc h h32

theorem parser.recursive.parse_iteration_statement_spec :
    parser.driver.EntrySpec .iteration_statement parser.recursive.parse_iteration_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .IterationStatement) ctx hm hc h h32

theorem parser.recursive.parse_jsdoc_function_type_spec :
    parser.driver.EntrySpec .jsdoc_function_type parser.recursive.parse_jsdoc_function_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsdocFunctionType) ctx hm hc h h32

theorem parser.recursive.parse_jsdoc_non_nullable_type_spec :
    parser.driver.EntrySpec .jsdoc_non_nullable_type parser.recursive.parse_jsdoc_non_nullable_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsdocNonNullableType) ctx hm hc h h32

theorem parser.recursive.parse_jsdoc_parameter_spec :
    parser.driver.EntrySpec .jsdoc_parameter parser.recursive.parse_jsdoc_parameter :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsdocParameter) ctx hm hc h h32

theorem parser.recursive.parse_jsdoc_parameter_type_spec :
    parser.driver.EntrySpec .jsdoc_parameter_type parser.recursive.parse_jsdoc_parameter_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsdocParameterType) ctx hm hc h h32

theorem parser.recursive.parse_jsdoc_parameters_spec :
    parser.driver.EntrySpec .jsdoc_parameters parser.recursive.parse_jsdoc_parameters :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .JsdocParameters) ctx hm hc h h32

theorem parser.recursive.parse_jsdoc_question_type_spec :
    parser.driver.EntrySpec .jsdoc_question_type parser.recursive.parse_jsdoc_question_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsdocQuestionType) ctx hm hc h h32

theorem parser.recursive.parse_jsx_attribute_spec :
    parser.driver.EntrySpec .jsx_attribute parser.recursive.parse_jsx_attribute :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxAttribute) ctx hm hc h h32

theorem parser.recursive.parse_jsx_attribute_value_spec :
    parser.driver.EntrySpec .jsx_attribute_value parser.recursive.parse_jsx_attribute_value :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxAttributeValue) ctx hm hc h h32

theorem parser.recursive.parse_jsx_attributes_spec :
    parser.driver.EntrySpec .jsx_attributes parser.recursive.parse_jsx_attributes :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxAttributes) ctx hm hc h h32

theorem parser.recursive.parse_jsx_child_spec :
    parser.driver.EntrySpec .jsx_child parser.recursive.parse_jsx_child :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxChild) ctx hm hc h h32

theorem parser.recursive.parse_jsx_children_spec :
    parser.driver.EntrySpec .jsx_children parser.recursive.parse_jsx_children :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .JsxChildren) ctx hm hc h h32

theorem parser.recursive.parse_jsx_element_spec :
    parser.driver.EntrySpec .jsx_element parser.recursive.parse_jsx_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxElement) ctx hm hc h h32

theorem parser.recursive.parse_jsx_expression_spec :
    parser.driver.EntrySpec .jsx_expression parser.recursive.parse_jsx_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxExpression) ctx hm hc h h32

theorem parser.recursive.parse_jsx_fragment_spec :
    parser.driver.EntrySpec .jsx_fragment parser.recursive.parse_jsx_fragment :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxFragment) ctx hm hc h h32

theorem parser.recursive.parse_jsx_opening_element_spec :
    parser.driver.EntrySpec .jsx_opening_element parser.recursive.parse_jsx_opening_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxOpeningElement) ctx hm hc h h32

theorem parser.recursive.parse_jsx_self_closing_element_spec :
    parser.driver.EntrySpec .jsx_self_closing_element parser.recursive.parse_jsx_self_closing_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxSelfClosingElement) ctx hm hc h h32

theorem parser.recursive.parse_jsx_spread_attribute_spec :
    parser.driver.EntrySpec .jsx_spread_attribute parser.recursive.parse_jsx_spread_attribute :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxSpreadAttribute) ctx hm hc h h32

theorem parser.recursive.parse_jsx_spread_child_spec :
    parser.driver.EntrySpec .jsx_spread_child parser.recursive.parse_jsx_spread_child :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .JsxSpreadChild) ctx hm hc h h32

theorem parser.recursive.parse_labelled_statement_spec :
    parser.driver.EntrySpec .labelled_statement parser.recursive.parse_labelled_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .LabelledStatement) ctx hm hc h h32

theorem parser.recursive.parse_left_hand_side_spec :
    parser.driver.EntrySpec .left_hand_side parser.recursive.parse_left_hand_side :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .LeftHandSide) ctx hm hc h h32

theorem parser.recursive.parse_logical_and_spec :
    parser.driver.EntrySpec .logical_and parser.recursive.parse_logical_and :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .LogicalAnd) ctx hm hc h h32

theorem parser.recursive.parse_logical_or_spec :
    parser.driver.EntrySpec .logical_or parser.recursive.parse_logical_or :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .LogicalOr) ctx hm hc h h32

theorem parser.recursive.parse_mapped_type_spec :
    parser.driver.EntrySpec .mapped_type parser.recursive.parse_mapped_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .MappedType) ctx hm hc h h32

theorem parser.recursive.parse_mapped_type_parameter_spec :
    parser.driver.EntrySpec .mapped_type_parameter parser.recursive.parse_mapped_type_parameter :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .MappedTypeParameter) ctx hm hc h h32

theorem parser.recursive.parse_member_expression_spec :
    parser.driver.EntrySpec .member_expression parser.recursive.parse_member_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .MemberExpression) ctx hm hc h h32

theorem parser.recursive.parse_method_declaration_spec :
    parser.driver.EntrySpec .method_declaration parser.recursive.parse_method_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .MethodDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_module_attributes_spec :
    parser.driver.EntrySpec .module_attributes parser.recursive.parse_module_attributes :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ModuleAttributes) ctx hm hc h h32

theorem parser.recursive.parse_module_block_spec :
    parser.driver.EntrySpec .module_block parser.recursive.parse_module_block :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ModuleBlock) ctx hm hc h h32

theorem parser.recursive.parse_module_declaration_spec :
    parser.driver.EntrySpec .module_declaration parser.recursive.parse_module_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ModuleDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_module_reference_spec :
    parser.driver.EntrySpec .module_reference parser.recursive.parse_module_reference :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ModuleReference) ctx hm hc h h32

theorem parser.recursive.parse_module_specifier_spec :
    parser.driver.EntrySpec .module_specifier parser.recursive.parse_module_specifier :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ModuleSpecifier) ctx hm hc h h32

theorem parser.recursive.parse_multiplicative_spec :
    parser.driver.EntrySpec .multiplicative parser.recursive.parse_multiplicative :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Multiplicative) ctx hm hc h h32

theorem parser.recursive.parse_named_signature_spec :
    parser.driver.EntrySpec .named_signature parser.recursive.parse_named_signature :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .NamedSignature) ctx hm hc h h32

theorem parser.recursive.parse_named_tuple_member_spec :
    parser.driver.EntrySpec .named_tuple_member parser.recursive.parse_named_tuple_member :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .NamedTupleMember) ctx hm hc h h32

theorem parser.recursive.parse_namespace_body_spec :
    parser.driver.EntrySpec .namespace_body parser.recursive.parse_namespace_body :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .NamespaceBody) ctx hm hc h h32

theorem parser.recursive.parse_new_expression_spec :
    parser.driver.EntrySpec .new_expression parser.recursive.parse_new_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .NewExpression) ctx hm hc h h32

theorem parser.recursive.parse_object_binding_pattern_spec :
    parser.driver.EntrySpec .object_binding_pattern parser.recursive.parse_object_binding_pattern :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ObjectBindingPattern) ctx hm hc h h32

theorem parser.recursive.parse_object_literal_spec :
    parser.driver.EntrySpec .object_literal parser.recursive.parse_object_literal :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ObjectLiteral) ctx hm hc h h32

theorem parser.recursive.parse_optional_chain_spec :
    parser.driver.EntrySpec .optional_chain parser.recursive.parse_optional_chain :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Chain .OptionalChain) ctx hm hc h h32

theorem parser.recursive.parse_optional_suffix_spec :
    parser.driver.EntrySpec .optional_suffix parser.recursive.parse_optional_suffix :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Access .OptionalSuffix) ctx hm hc h h32

theorem parser.recursive.parse_optional_type_spec :
    parser.driver.EntrySpec .optional_type parser.recursive.parse_optional_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .OptionalType) ctx hm hc h h32

theorem parser.recursive.parse_parameter_spec :
    parser.driver.EntrySpec .parameter parser.recursive.parse_parameter :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Parameter) ctx hm hc h h32

theorem parser.recursive.parse_parameter_list_spec :
    parser.driver.EntrySpec .parameter_list parser.recursive.parse_parameter_list :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .ParameterList) ctx hm hc h h32

theorem parser.recursive.parse_parenthesized_head_spec :
    parser.driver.EntrySpec .parenthesized_head parser.recursive.parse_parenthesized_head :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .ParenthesizedHead) ctx hm hc h h32

theorem parser.recursive.parse_parenthesized_type_spec :
    parser.driver.EntrySpec .parenthesized_type parser.recursive.parse_parenthesized_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ParenthesizedType) ctx hm hc h h32

theorem parser.recursive.parse_postfix_type_spec :
    parser.driver.EntrySpec .postfix_type parser.recursive.parse_postfix_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .PostfixType) ctx hm hc h h32

theorem parser.recursive.parse_primary_expression_spec :
    parser.driver.EntrySpec .primary_expression parser.recursive.parse_primary_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .PrimaryExpression) ctx hm hc h h32

theorem parser.recursive.parse_primary_type_spec :
    parser.driver.EntrySpec .primary_type parser.recursive.parse_primary_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .PrimaryType) ctx hm hc h h32

theorem parser.recursive.parse_property_spec :
    parser.driver.EntrySpec .property parser.recursive.parse_property :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Property) ctx hm hc h h32

theorem parser.recursive.parse_property_declaration_spec :
    parser.driver.EntrySpec .property_declaration parser.recursive.parse_property_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .PropertyDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_property_list_spec :
    parser.driver.EntrySpec .property_list parser.recursive.parse_property_list :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .PropertyList) ctx hm hc h h32

theorem parser.recursive.parse_property_name_spec :
    parser.driver.EntrySpec .property_name parser.recursive.parse_property_name :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .PropertyName) ctx hm hc h h32

theorem parser.recursive.parse_relational_spec :
    parser.driver.EntrySpec .relational parser.recursive.parse_relational :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Relational) ctx hm hc h h32

theorem parser.recursive.parse_remap_spec :
    parser.driver.EntrySpec .remap parser.recursive.parse_remap :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Remap) ctx hm hc h h32

theorem parser.recursive.parse_rest_type_spec :
    parser.driver.EntrySpec .rest_type parser.recursive.parse_rest_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .RestType) ctx hm hc h h32

theorem parser.recursive.parse_return_annotation_spec :
    parser.driver.EntrySpec .return_annotation parser.recursive.parse_return_annotation :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ReturnAnnotation) ctx hm hc h h32

theorem parser.recursive.parse_return_statement_spec :
    parser.driver.EntrySpec .return_statement parser.recursive.parse_return_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ReturnStatement) ctx hm hc h h32

theorem parser.recursive.parse_set_accessor_spec :
    parser.driver.EntrySpec .set_accessor parser.recursive.parse_set_accessor :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .SetAccessor) ctx hm hc h h32

theorem parser.recursive.parse_shift_spec :
    parser.driver.EntrySpec .shift parser.recursive.parse_shift :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Shift) ctx hm hc h h32

theorem parser.recursive.parse_signature_return_spec :
    parser.driver.EntrySpec .signature_return parser.recursive.parse_signature_return :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .SignatureReturn) ctx hm hc h h32

theorem parser.recursive.parse_spread_element_spec :
    parser.driver.EntrySpec .spread_element parser.recursive.parse_spread_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .SpreadElement) ctx hm hc h h32

theorem parser.recursive.parse_statement_spec :
    parser.driver.EntrySpec .statement parser.recursive.parse_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .Statement) ctx hm hc h h32

theorem parser.recursive.parse_statement_list_spec :
    parser.driver.EntrySpec .statement_list parser.recursive.parse_statement_list :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .StatementList) ctx hm hc h h32

theorem parser.recursive.parse_statement_list_item_spec :
    parser.driver.EntrySpec .statement_list_item parser.recursive.parse_statement_list_item :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .StatementListItem) ctx hm hc h h32

theorem parser.recursive.parse_static_block_spec :
    parser.driver.EntrySpec .static_block parser.recursive.parse_static_block :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .StaticBlock) ctx hm hc h h32

theorem parser.recursive.parse_switch_statement_spec :
    parser.driver.EntrySpec .switch_statement parser.recursive.parse_switch_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .SwitchStatement) ctx hm hc h h32

theorem parser.recursive.parse_tagged_template_spec :
    parser.driver.EntrySpec .tagged_template parser.recursive.parse_tagged_template :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TaggedTemplate) ctx hm hc h h32

theorem parser.recursive.parse_tagged_template_span_spec :
    parser.driver.EntrySpec .tagged_template_span parser.recursive.parse_tagged_template_span :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TaggedTemplateSpan) ctx hm hc h h32

theorem parser.recursive.parse_template_expression_spec :
    parser.driver.EntrySpec .template_expression parser.recursive.parse_template_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TemplateExpression) ctx hm hc h h32

theorem parser.recursive.parse_template_literal_type_spec :
    parser.driver.EntrySpec .template_literal_type parser.recursive.parse_template_literal_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TemplateLiteralType) ctx hm hc h h32

theorem parser.recursive.parse_template_span_spec :
    parser.driver.EntrySpec .template_span parser.recursive.parse_template_span :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TemplateSpan) ctx hm hc h h32

theorem parser.recursive.parse_template_type_span_spec :
    parser.driver.EntrySpec .template_type_span parser.recursive.parse_template_type_span :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TemplateTypeSpan) ctx hm hc h h32

theorem parser.recursive.parse_this_parameter_spec :
    parser.driver.EntrySpec .this_parameter parser.recursive.parse_this_parameter :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ThisParameter) ctx hm hc h h32

theorem parser.recursive.parse_throw_statement_spec :
    parser.driver.EntrySpec .throw_statement parser.recursive.parse_throw_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .ThrowStatement) ctx hm hc h h32

theorem parser.recursive.parse_try_statement_spec :
    parser.driver.EntrySpec .try_statement parser.recursive.parse_try_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TryStatement) ctx hm hc h h32

theorem parser.recursive.parse_tuple_element_spec :
    parser.driver.EntrySpec .tuple_element parser.recursive.parse_tuple_element :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TupleElement) ctx hm hc h h32

theorem parser.recursive.parse_tuple_element_type_spec :
    parser.driver.EntrySpec .tuple_element_type parser.recursive.parse_tuple_element_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TupleElementType) ctx hm hc h h32

theorem parser.recursive.parse_tuple_type_spec :
    parser.driver.EntrySpec .tuple_type parser.recursive.parse_tuple_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TupleType) ctx hm hc h h32

theorem parser.recursive.parse_type_spec :
    parser.driver.EntrySpec .type parser.recursive.parse_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .«Type») ctx hm hc h h32

theorem parser.recursive.parse_type_alias_body_spec :
    parser.driver.EntrySpec .type_alias_body parser.recursive.parse_type_alias_body :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeAliasBody) ctx hm hc h h32

theorem parser.recursive.parse_type_alias_declaration_spec :
    parser.driver.EntrySpec .type_alias_declaration parser.recursive.parse_type_alias_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeAliasDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_type_argument_spec :
    parser.driver.EntrySpec .type_argument parser.recursive.parse_type_argument :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeArgument) ctx hm hc h h32

theorem parser.recursive.parse_type_arguments_spec :
    parser.driver.EntrySpec .type_arguments parser.recursive.parse_type_arguments :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .TypeArguments) ctx hm hc h h32

theorem parser.recursive.parse_type_arguments_in_expression_spec :
    parser.driver.EntrySpec .type_arguments_in_expression parser.recursive.parse_type_arguments_in_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .TypeArgumentsInExpression) ctx hm hc h h32

theorem parser.recursive.parse_type_assertion_spec :
    parser.driver.EntrySpec .type_assertion parser.recursive.parse_type_assertion :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeAssertion) ctx hm hc h h32

theorem parser.recursive.parse_type_literal_spec :
    parser.driver.EntrySpec .type_literal parser.recursive.parse_type_literal :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeLiteral) ctx hm hc h h32

theorem parser.recursive.parse_type_member_spec :
    parser.driver.EntrySpec .type_member parser.recursive.parse_type_member :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeMember) ctx hm hc h h32

theorem parser.recursive.parse_type_member_list_spec :
    parser.driver.EntrySpec .type_member_list parser.recursive.parse_type_member_list :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Items .TypeMemberList) ctx hm hc h h32

theorem parser.recursive.parse_type_operator_spec :
    parser.driver.EntrySpec .type_operator parser.recursive.parse_type_operator :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeOperator) ctx hm hc h h32

theorem parser.recursive.parse_type_or_predicate_spec :
    parser.driver.EntrySpec .type_or_predicate parser.recursive.parse_type_or_predicate :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeOrPredicate) ctx hm hc h h32

theorem parser.recursive.parse_type_parameter_spec :
    parser.driver.EntrySpec .type_parameter parser.recursive.parse_type_parameter :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeParameter) ctx hm hc h h32

theorem parser.recursive.parse_type_parameters_spec :
    parser.driver.EntrySpec .type_parameters parser.recursive.parse_type_parameters :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Delimited .TypeParameters) ctx hm hc h h32

theorem parser.recursive.parse_type_predicate_spec :
    parser.driver.EntrySpec .type_predicate parser.recursive.parse_type_predicate :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypePredicate) ctx hm hc h h32

theorem parser.recursive.parse_type_query_spec :
    parser.driver.EntrySpec .type_query parser.recursive.parse_type_query :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeQuery) ctx hm hc h h32

theorem parser.recursive.parse_type_reference_spec :
    parser.driver.EntrySpec .type_reference parser.recursive.parse_type_reference :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .TypeReference) ctx hm hc h h32

theorem parser.recursive.parse_unary_expression_spec :
    parser.driver.EntrySpec .unary_expression parser.recursive.parse_unary_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .UnaryExpression) ctx hm hc h h32

theorem parser.recursive.parse_union_type_spec :
    parser.driver.EntrySpec .union_type parser.recursive.parse_union_type :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .UnionType) ctx hm hc h h32

theorem parser.recursive.parse_update_expression_spec :
    parser.driver.EntrySpec .update_expression parser.recursive.parse_update_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .UpdateExpression) ctx hm hc h h32

theorem parser.recursive.parse_using_declaration_spec :
    parser.driver.EntrySpec .using_declaration parser.recursive.parse_using_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .UsingDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_variable_declaration_spec :
    parser.driver.EntrySpec .variable_declaration parser.recursive.parse_variable_declaration :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .VariableDeclaration) ctx hm hc h h32

theorem parser.recursive.parse_variable_statement_spec :
    parser.driver.EntrySpec .variable_statement parser.recursive.parse_variable_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .VariableStatement) ctx hm hc h h32

theorem parser.recursive.parse_while_statement_spec :
    parser.driver.EntrySpec .while_statement parser.recursive.parse_while_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .WhileStatement) ctx hm hc h h32

theorem parser.recursive.parse_with_statement_spec :
    parser.driver.EntrySpec .with_statement parser.recursive.parse_with_statement :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .WithStatement) ctx hm hc h h32

theorem parser.recursive.parse_yield_expression_spec :
    parser.driver.EntrySpec .yield_expression parser.recursive.parse_yield_expression :=
  fun src s q ctx hm hc h h32 =>
    parser.driver.probe_complete_spec src s q (.Node .YieldExpression) ctx hm hc h h32

end seedbed_typescript
