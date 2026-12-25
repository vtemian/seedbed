import Spec.TypeScript.Form
import Spec.TypeScript.Terminator

namespace Spec.TypeScript.Initial

structure Items (α : Type) where
  span : Span
  values : List α
  trailingComma : Bool := false
  deriving Repr

inductive Shape (α : Type) where
  | identifier
  | numberKeyword
  | thisKeyword
  | typeReference (name : α) (arguments : Option (Items α))
  | typeParameter (name : α)
  | parameter (name : α) (annotation : Option α)
  | numericLiteral
  | bigIntLiteral
  | stringLiteral
  | regularExpressionLiteral
  | parenthesizedExpression (value : α)
  | slashToken
  | greaterThanGreaterThanToken
  | equalsGreaterThanToken
  | binaryExpression (lhs op rhs : α)
  | propertyAccessExpression (base name : α)
  | callExpression (base : α) (types : Option (Items α)) (args : Items α)
  | arrowFunction (types params : Items α) (arrow body : α)
  | jsxSelfClosingElement (tagName : α) (types : Option (Items α)) (attrs : α)
  | jsxAttributes (properties : Items α)
  | jsxAttribute (name value : α)
  | jsxExpression (value : α)
  | sourceFile (statements : Items α) (endOfFile : α)
  | endOfFileToken
  | variableStatement (declarationList : α)
  | variableDeclarationList (keyword : TokenKind) (declarations : Items α)
  | variableDeclaration (name : α) (annotation : Option α) (initializer : α)
  | expressionStatement (value : α)
  | ifStatement (condition yes : α) (otherwise : Option α)
  deriving Repr

inductive Node where
  | mk (span : Span) (kind : Shape Node)
  deriving Repr

def Node.span : Node → Span
  | .mk s _ => s

def Node.kind : Node → Shape Node
  | .mk _ k => k

structure Delimited where
  span : Span
  items : Items Node
  deriving Repr

inductive AccessAction (α : Type) where
  | call (args : Items α)
  | tagged (template : α)
  | instantiation (types : Items α)
  | genericCall (types args : Items α)
  | genericTagged (types : Items α) (template : α)
  | property (name : α)
  | element (index : α)
  | nonNull

structure AccessStep (α : Type) where
  access : AccessAction α
  stop : Nat

structure Chain (α : Type) where
  questionDot : α
  first : AccessStep α
  rest : List (AccessStep α)

inductive ResultKind where
  | node | items | delimited | terminator | access | chain | lexical | check | file
  deriving DecidableEq, Repr

abbrev ResultKind.interpret (node delimited : Type) : ResultKind → Type
  | .node => node
  | .items => Items node
  | .delimited => delimited
  | .terminator => Terminator
  | .access => AccessAction node
  | .chain => Chain node
  | .lexical | .check | .file => Empty

abbrev ResultKind.denote := ResultKind.interpret Node Delimited

abbrev resultKind : Rule → ResultKind
  | .file | .array_elements | .property_list | .modifier_list | .decorator_list | .type_member_list => .items
  | .statement_list | .jsx_children => .items
  | .terminator | .automatic_semicolon | .do_while_terminator | .for_separator
  | .type_member_terminator => .terminator
  | .parenthesized_head | .generic_arrow_head | .class_body
  | .type_arguments | .type_parameters | .parameter_list | .arguments
  | .type_arguments_in_expression | .jsdoc_parameters | .index_parameters => .delimited
  | .optional_suffix => .access
  | .optional_chain => .chain
  | .duplicate_jsx_attribute | .jsdoc_type_check | .enum_member_check
  | .regex_pattern | .regex_flag | .regex_group | .regex_escape | .regex_class
  | .regex_property
  | .import_clause_check | .import_argument | .attribute_check | .dynamic_name | .form_check
  | .ambient_check | .ambient_module_check | .module_placement | .namespace_check
  | .angle_list | .generic_parameter | .tuple_check | .type_context | .index_check
  | .type_operator_check | .predicate_check | .reserved_type_name
  | .member_modifier | .class_member_check | .overload_check
  | .field_check | .modifier_check | .decorator_check
  | .parameter_check | .receiver_check | .parameter_property | .parameter_default
  | .accessor_check | .constructor_check | .method_check | .generator_check | .await_check
  | .class_private | .heritage_check | .yield_check
  | .assignment_target | .update_target | .loop_target | .operator_check | .meta_check
  | .private_check | .super_check | .rest_pattern | .spread_pattern | .object_check
  | .variable_context
  | .directives | .strict_names | .control_flow | .labels | .loop_head | .switch | .throw
  | .variable_list | .variable_binding | .jsx_check | .angle_check => .check
  | .pragma | .reference_directive | .amd_directive
  | .external_module_indicator | .reparse_module | .source_file => .file
  | .source_character | .utf8_sequence | .conflict_marker
  | .white_space | .line_terminator | .line_terminator_sequence => .lexical
  | .source_start | .single_line_comment | .multi_line_comment | .trivia => .lexical
  | .unicode_escape | .identifier_start | .identifier_part => .lexical
  | .identifier_name | .private_identifier | .jsx_identifier | .keyword | .contextual_word => .lexical
  | .digits | .decimal_integer | .fraction | .exponent | .binary_integer | .octal_integer
  | .hex_integer | .legacy_integer | .bigint | .numeric_literal => .lexical
  | .line_continuation | .legacy_escape | .hex_escape | .escape_sequence
  | .string_character | .string_literal => .lexical
  | .punctuator | .optional_chain_punctuator | .division_punctuator
  | .type_open | .type_close | .type_prefix => .lexical
  | .regexp_escape | .regexp_class | .regexp_body | .regexp_flags | .regexp_literal => .lexical
  | .template_escape | .no_substitution_template | .template_head
  | .template_middle | .template_tail => .lexical
  | .jsx_text | .jsx_attribute_string | .jsx_delimiter => .lexical
  | .type | .annotation | .type_parameter | .type_assertion
  | .parameter | .this_parameter | .rest_parameter | .call_signature
  | .type_literal | .type_member | .named_signature | .index_signature | .accessor_signature
  | .mapped_type | .mapped_type_parameter | .readonly_modifier | .optional_modifier | .remap
  | .template_literal_type | .template_type_span
  | .import_type | .import_type_body | .import_type_attributes | .import_attributes | .attribute_entry
  | .modifier | .decorator | .decorator_expression
  | .primary_type | .keyword_type | .this_type | .literal_type | .type_reference
  | .entity_name | .qualified_name | .parenthesized_type | .type_argument
  | .type_query | .postfix_type | .type_operator
  | .infer_type | .intersection_type | .union_type | .conditional_type
  | .tuple_type | .tuple_element | .named_tuple_member | .tuple_element_type | .rest_type | .optional_type
  | .function_type | .constructor_type | .signature_return
  | .type_or_predicate | .type_predicate | .asserts_predicate
  | .jsdoc_all_type | .jsdoc_question_type | .jsdoc_non_nullable_type | .jsdoc_function_type
  | .jsdoc_parameter | .jsdoc_parameter_type | .jsdoc_namepath_type
  | .declaration | .type_alias_declaration | .type_alias_body | .interface_declaration
  | .heritage_clause | .heritage_element
  | .statement_list_item | .block | .empty_statement | .expression_statement
  | .enum_declaration | .enum_member
  | .module_declaration | .namespace_body | .namespace_segment | .module_block | .ambient_module
  | .global_augmentation
  | .module_export_name | .import_specifier | .export_specifier | .named_imports | .named_exports
  | .namespace_import | .named_bindings | .import_clause | .module_specifier | .import_declaration
  | .module_reference | .external_module_reference | .import_equals_declaration | .namespace_export
  | .export_clause | .export_declaration | .export_default | .export_assignment
  | .namespace_export_declaration | .exported_declaration | .module_attributes | .assert_clause
  | .variable_declaration | .definite_assignment | .declaration_list | .using_declaration
  | .await_using_declaration | .if_statement | .labelled_statement | .break_statement
  | .continue_statement | .return_statement | .throw_statement | .with_statement
  | .debugger_statement | .iteration_statement | .while_statement | .do_statement | .for_statement
  | .for_init | .for_binding | .switch_statement | .case_block | .case_clause | .default_clause
  | .try_statement | .catch_clause | .finally_clause
  | .async_arrow_head | .single_parameter
  | .return_annotation
  | .function_body | .function_declaration | .function_expression | .method_declaration
  | .get_accessor | .set_accessor
  | .class_declaration | .class_expression | .class_element | .constructor_declaration
  | .property_declaration | .auto_accessor | .static_block | .semicolon_element
  | .jsx_tag_name | .jsx_member_name | .jsx_namespaced_name | .jsx_attribute_name
  | .jsx_opening_element | .jsx_closing_element | .jsx_attributes | .jsx_attribute_value
  | .jsx_spread_attribute | .jsx_expression | .jsx_spread_child | .jsx_child | .jsx_element
  | .jsx_fragment | .jsx_opening_fragment | .jsx_closing_fragment
  | .statement | .variable_statement | .expression | .assignment_expression
  | .arrow_function | .conditional_expression | .shift | .multiplicative
  | .update_expression | .unary_expression | .await_expression | .exponentiation_expression
  | .additive | .relational | .equality | .bitwise_and | .bitwise_xor | .bitwise_or
  | .logical_and | .logical_or | .assignment_operator
  | .yield_expression | .array_literal | .array_element | .spread_element
  | .object_literal | .property | .computed_name
  | .binding_name | .array_binding_pattern | .object_binding_pattern
  | .binding_element | .binding_property | .rest_binding | .initializer
  | .template_expression | .template_span | .tagged_template | .tagged_template_span | .argument
  | .member_expression | .new_expression | .property_access | .element_access
  | .left_hand_side | .primary_expression | .literal | .jsx_self_closing_element
  | .identifier_reference | .binding_identifier | .label_identifier | .property_identifier | .private_name
  | .this_expression | .super_keyword | .super_expression | .import_head
  | .identifier_or_keyword | .meta_property | .property_name
  | .jsx_attribute | .concise_body => .node

abbrev Value (r : Rule) : Type := (resultKind r).denote

abbrev Body (r : Rule) := Form Value r

def identAs {r} (role : NameRole) : Body r Node :=
  .map (fun t => ⟨t.span, .identifier⟩) (.name .normal role)

def ident {r} : Body r Node := identAs .ordinary

end Spec.TypeScript.Initial
