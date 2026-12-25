import Lean.Elab.Tactic.Basic
import Spec.TypeScript.Lexical.Keyword
import Spec.TypeScript.Lexical.Projection
import Spec.TypeScript.Lexical.Punctuators
import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript

inductive Rule where
  | source_character | utf8_sequence | source_start | white_space | line_terminator | line_terminator_sequence
  | single_line_comment | multi_line_comment | conflict_marker | trivia
  | unicode_escape | identifier_start | identifier_part
  | identifier_name | private_identifier | jsx_identifier | keyword | contextual_word
  | digits | decimal_integer | fraction | exponent | binary_integer | octal_integer | hex_integer
  | legacy_integer | bigint | numeric_literal
  | line_continuation | legacy_escape | hex_escape | escape_sequence | string_character | string_literal
  | punctuator | optional_chain_punctuator | division_punctuator | type_open | type_close | type_prefix
  | regexp_escape | regexp_class | regexp_body | regexp_flags | regexp_literal
  | template_escape | no_substitution_template | template_head | template_middle | template_tail
  | jsx_text | jsx_attribute_string | jsx_delimiter
  | file | statement | variable_statement | annotation | type | type_arguments
  | expression | assignment_expression | arrow_function | conditional_expression
  | shift | multiplicative | left_hand_side | primary_expression
  | jsx_self_closing_element | jsx_attribute | type_assertion
  | type_parameter | type_parameters | parameter_list | concise_body
  | duplicate_jsx_attribute | jsdoc_type_check | enum_member_check
  | regex_pattern | regex_flag | regex_group | regex_escape | regex_class
  | regex_property
  | import_clause_check | import_argument | attribute_check | dynamic_name | form_check
  | ambient_check | ambient_module_check | module_placement | namespace_check
  | angle_list | generic_parameter | tuple_check | type_context | index_check
  | type_operator_check | predicate_check | reserved_type_name
  | member_modifier | class_member_check | overload_check
  | field_check | modifier_check | decorator_check
  | parameter_check | receiver_check | parameter_property | parameter_default
  | accessor_check | constructor_check | method_check | generator_check | await_check
  | class_private | heritage_check | yield_check
  | assignment_target | update_target | loop_target | operator_check | meta_check
  | private_check | super_check | rest_pattern | spread_pattern | object_check
  | variable_context
  | directives | strict_names | control_flow | labels | loop_head | switch | throw
  | variable_list | variable_binding | jsx_check | angle_check
  | terminator | automatic_semicolon | do_while_terminator | for_separator
  | literal
  | identifier_reference | binding_identifier | label_identifier | property_identifier | private_name
  | this_expression | super_keyword | super_expression | import_head | identifier_or_keyword | meta_property
  | property_name
  | update_expression | unary_expression | await_expression | exponentiation_expression
  | additive | relational | equality | bitwise_and | bitwise_xor | bitwise_or | logical_and | logical_or
  | assignment_operator
  | yield_expression
  | array_literal | array_elements | array_element | spread_element
  | object_literal | property_list | property | computed_name
  | binding_name | array_binding_pattern | object_binding_pattern
  | binding_element | binding_property | rest_binding | initializer
  | template_expression | template_span | tagged_template | tagged_template_span
  | arguments | argument | member_expression | new_expression | property_access | element_access
  | optional_chain | optional_suffix
  | type_arguments_in_expression
  | primary_type | keyword_type | this_type | literal_type | type_reference
  | entity_name | qualified_name | parenthesized_type | type_argument
  | type_query | postfix_type | type_operator
  | infer_type | intersection_type | union_type | conditional_type
  | tuple_type | tuple_element | named_tuple_member | tuple_element_type | rest_type | optional_type
  | function_type | constructor_type | signature_return
  | type_or_predicate | type_predicate | asserts_predicate
  | jsdoc_all_type | jsdoc_question_type | jsdoc_non_nullable_type | jsdoc_function_type
  | jsdoc_parameters | jsdoc_parameter | jsdoc_parameter_type | jsdoc_namepath_type
  | parameter | this_parameter | rest_parameter | call_signature
  | modifier | modifier_list | decorator_list | decorator | decorator_expression
  | type_member_terminator
  | type_literal | type_member_list | type_member | named_signature
  | index_signature | index_parameters | accessor_signature
  | mapped_type | mapped_type_parameter | readonly_modifier | optional_modifier | remap
  | template_literal_type | template_type_span
  | import_type | import_type_body | import_type_attributes | import_attributes | attribute_entry
  | declaration | type_alias_declaration | type_alias_body | interface_declaration
  | heritage_clause | heritage_element
  | statement_list | statement_list_item | block | empty_statement | expression_statement
  | enum_declaration | enum_member
  | module_declaration | namespace_body | namespace_segment | module_block | ambient_module
  | global_augmentation
  | module_export_name | import_specifier | export_specifier | named_imports | named_exports
  | namespace_import | named_bindings | import_clause | module_specifier | import_declaration
  | module_reference | external_module_reference | import_equals_declaration | namespace_export
  | export_clause | export_declaration | export_default | export_assignment
  | namespace_export_declaration | exported_declaration | module_attributes | assert_clause
  | variable_declaration | definite_assignment | declaration_list | using_declaration
  | await_using_declaration | if_statement | labelled_statement | break_statement
  | continue_statement | return_statement | throw_statement | with_statement
  | debugger_statement | iteration_statement | while_statement | do_statement | for_statement
  | for_init | for_binding | switch_statement | case_block | case_clause | default_clause
  | try_statement | catch_clause | finally_clause
  | async_arrow_head | single_parameter | parenthesized_head | generic_arrow_head
  | return_annotation
  | function_body | function_declaration | function_expression | method_declaration
  | get_accessor | set_accessor
  | class_declaration | class_expression | class_body | class_element | constructor_declaration
  | property_declaration | auto_accessor | static_block | semicolon_element
  | jsx_tag_name | jsx_member_name | jsx_namespaced_name | jsx_attribute_name
  | jsx_children
  | jsx_opening_element | jsx_closing_element | jsx_attributes | jsx_attribute_value
  | jsx_spread_attribute | jsx_expression | jsx_spread_child | jsx_child | jsx_element
  | jsx_fragment | jsx_opening_fragment | jsx_closing_fragment
  | pragma | reference_directive | amd_directive
  | external_module_indicator | reparse_module | source_file
  deriving DecidableEq

inductive Modes where
  | both | ts | tsx
  deriving DecidableEq

structure Entry where
  label : String
  modes : Modes
  owner : Nat

def group (owner : Nat) (modes : Modes) (labels : List String) : List Entry :=
  labels.map fun label => ⟨label, modes, owner⟩

def punctuatorLabel (kind : TokenKind) : String :=
  String.ofList (kind.name.toList.flatMap fun c => if c.isUpper then ['_', c.toLower] else [c])

def punctuatorRows : List (String × Source) :=
  ordinaryPunctuators.map fun (kind, bytes) => (punctuatorLabel kind, bytes)

def Rule.alts : Rule → List Entry
  | .source_character => group 7 .both ["scalar"]
  | .utf8_sequence => group 7 .both ["ascii", "two_byte", "three_byte", "four_byte"]
  | .source_start => group 7 .both ["bom", "hashbang"]
  | .white_space => group 7 .both ["ascii", "unicode"]
  | .line_terminator => group 7 .both (lineTerminatorCodes.map Prod.fst)
  | .line_terminator_sequence => group 7 .both (lineTerminators.map Prod.fst)
  | .single_line_comment => group 7 .both ["slashes"]
  | .multi_line_comment => group 7 .both ["block"]
  | .conflict_marker => group 7 .both ["start", "base", "separator", "end"]
  | .trivia => group 7 .both
      ["white_space", "line_terminator", "single_line_comment", "multi_line_comment", "hashbang"]
  | .unicode_escape => group 8 .both ["fixed", "braced"]
  | .identifier_start | .identifier_part => group 8 .both ["raw", "escaped"]
  | .identifier_name => group 8 .both ["sequence"]
  | .private_identifier => group 8 .both ["hash"]
  | .jsx_identifier => group 14 .tsx ["plain", "hyphenated"]
  | .jsx_text => group 14 .tsx ["text", "multiline_space"]
  | .jsx_attribute_string => group 14 .tsx ["single", "double"]
  | .jsx_delimiter => group 14 .tsx ["less_slash", "less", "left_brace"]
  | .keyword => group 8 .both (reservedWords ++ futureReservedWords)
  | .contextual_word => group 8 .both contextualWords
  | .digits => group 9 .both ["plain", "separated"]
  | .decimal_integer => group 9 .both ["zero", "nonzero"]
  | .fraction => group 9 .both ["dot", "digits"]
  | .exponent => group 9 .both ["unsigned", "plus", "minus"]
  | .binary_integer | .octal_integer | .hex_integer => group 9 .both ["prefix"]
  | .legacy_integer => group 9 .both ["octal", "decimal"]
  | .bigint => group 9 .both ["decimal", "binary", "octal", "hex"]
  | .numeric_literal => group 9 .both ["decimal", "leading_dot", "binary", "octal", "hex", "bigint"]
  | .line_continuation => group 10 .both (lineTerminators.map Prod.fst)
  | .legacy_escape => group 10 .both ["octal", "non_octal_decimal"]
  | .hex_escape => group 10 .both ["two_digits"]
  | .escape_sequence => group 10 .both ["simple", "identity", "hex", "fixed", "braced", "continuation"]
  | .string_character => group 10 .both ["raw", "escaped", "continuation"]
  | .string_literal => group 10 .both ["single", "double"]
  | .punctuator => punctuatorRows.map fun (label, _) =>
      ⟨label, if label = "less_slash" then .tsx else .both, 11⟩
  | .optional_chain_punctuator => group 11 .both ["question_dot"]
  | .division_punctuator => group 11 .both ["slash", "slash_assign"]
  | .type_open => group 11 .both ["less", "left_shift"]
  | .type_close => group 11 .both
      ["greater", "greater_equal", "right_shift", "right_shift_assign", "unsigned_right_shift",
       "unsigned_right_shift_assign"]
  | .type_prefix => group 11 .both ["star", "star_assign", "question", "nullish"]
  | .regexp_escape => group 12 .both ["character"]
  | .regexp_class => group 12 .both ["brackets"]
  | .regexp_body => group 12 .both ["sequence"]
  | .regexp_flags => group 12 .both ["identifier_parts"]
  | .regexp_literal => group 12 .both ["bare", "flagged"]
  | .template_escape =>
      group 13 .both ["simple", "identity", "hex", "fixed", "braced", "continuation", "invalid"]
  | .no_substitution_template | .template_head | .template_middle | .template_tail =>
      group 13 .both ["valid", "invalid_escape"]
  | .file => group 18 .both ["elements"]
  | .terminator => group 18 .both ["explicit", "automatic"]
  | .automatic_semicolon => group 19 .both ["eof", "close_brace", "line_break"]
  | .do_while_terminator => group 19 .both ["ordinary", "same_line"]
  | .for_separator => group 19 .both ["explicit"]
  | .statement =>
      group 34 .both ["variable"] ++ group 36 .both ["if"] ++
      group 34 .both ["expression", "empty", "block", "declaration"] ++
      group 36 .both ["label", "break", "continue", "return", "throw", "debugger", "with"] ++
      group 37 .both ["iteration"] ++ group 38 .both ["switch", "try"]
  | .statement_list => group 18 .both ["items"]
  | .statement_list_item => group 18 .both ["statement"]
  | .block => group 18 .both ["braces"]
  | .empty_statement => group 34 .both ["semicolon"]
  | .expression_statement => group 34 .both ["value"]
  | .enum_declaration => group 54 .both ["enum"]
  | .enum_member => group 54 .both ["named"]
  | .module_declaration => group 54 .both ["named", "ambient", "global"]
  | .namespace_body => group 54 .both ["module", "namespace"]
  | .namespace_segment => group 54 .both ["dot"]
  | .module_block => group 54 .both ["braces"]
  | .ambient_module => group 54 .both ["quoted"]
  | .global_augmentation => group 54 .both ["global"]
  | .module_export_name => group 56 .both ["name", "string"]
  | .import_specifier => group 55 .both ["value", "alias", "type", "type_alias"]
  | .export_specifier => group 56 .both ["value", "alias", "type", "type_alias"]
  | .named_imports => group 55 .both ["braces"]
  | .named_exports => group 56 .both ["braces"]
  | .namespace_import => group 55 .both ["star"]
  | .named_bindings => group 55 .both ["namespace", "named"]
  | .import_clause => group 55 .both ["ordinary", "type", "defer"]
  | .module_specifier => group 55 .both ["string", "expression"]
  | .import_declaration => group 55 .both ["side_effect", "clause", "deferred_side_effect"]
  | .module_reference => group 57 .both ["external", "name", "dot", "type_dot"]
  | .external_module_reference => group 57 .both ["require"]
  | .import_equals_declaration => group 57 .both ["ordinary", "type"]
  | .namespace_export => group 56 .both ["star"]
  | .export_clause => group 56 .both ["named", "namespace"]
  | .export_declaration => group 56 .both ["star", "named", "namespace"]
  | .export_default => group 56 .both ["expression"]
  | .export_assignment => group 57 .both ["equals"]
  | .namespace_export_declaration => group 57 .both ["namespace"]
  | .exported_declaration => group 56 .both ["named", "default"]
  | .module_attributes => group 57 .both ["with", "assert"]
  | .assert_clause => group 57 .both ["assert"]
  | .variable_declaration => group 35 .both ["binding"]
  | .definite_assignment => group 35 .both ["bang"]
  | .declaration_list => group 35 .both ["var", "let", "const", "using", "await_using"]
  | .using_declaration => group 35 .both ["using"]
  | .await_using_declaration => group 35 .both ["await_using"]
  | .if_statement => group 36 .both ["then", "else"]
  | .labelled_statement => group 36 .both ["label"]
  | .break_statement => group 36 .both ["jump"]
  | .continue_statement => group 36 .both ["jump"]
  | .return_statement => group 36 .both ["return"]
  | .throw_statement => group 36 .both ["expression", "line_break"]
  | .with_statement => group 36 .both ["body"]
  | .debugger_statement => group 36 .both ["debugger"]
  | .iteration_statement => group 37 .both ["while", "do", "for"]
  | .while_statement => group 37 .both ["loop"]
  | .do_statement => group 37 .both ["loop"]
  | .for_statement => group 37 .both ["head", "classic", "in", "of"]
  | .for_init => group 37 .both ["expression", "binding"]
  | .for_binding => group 37 .both ["declaration"]
  | .switch_statement => group 38 .both ["switch"]
  | .case_block => group 38 .both ["braces"]
  | .case_clause => group 38 .both ["case"]
  | .default_clause => group 38 .both ["default"]
  | .try_statement => group 38 .both ["try"]
  | .catch_clause => group 38 .both ["bare", "binding"]
  | .finally_clause => group 38 .both ["finally"]
  | .async_arrow_head => group 33 .both ["async"]
  | .single_parameter => group 33 .both ["identifier"]
  | .parenthesized_head => group 33 .both ["parameters"]
  | .generic_arrow_head => group 33 .both ["parameters"]
  | .return_annotation => group 33 .both ["colon"]
  | .function_body => group 40 .both ["block"]
  | .function_declaration => group 40 .both ["ordinary", "generator", "async", "async_generator"]
  | .function_expression => group 40 .both ["ordinary", "generator", "async", "async_generator"]
  | .method_declaration => group 40 .both ["ordinary", "generator", "async", "async_generator"]
  | .get_accessor => group 40 .both ["getter"]
  | .set_accessor => group 40 .both ["setter"]
  | .class_declaration => group 41 .both ["class"]
  | .class_expression => group 41 .both ["class"]
  | .class_body => group 42 .both ["braces"]
  | .class_element => group 42 .both
      ["empty", "modifiers", "static_block", "getter", "setter", "constructor", "index",
       "method", "property", "accessor"]
  | .constructor_declaration => group 42 .both ["keyword", "quoted"]
  | .property_declaration => group 42 .both ["field"]
  | .auto_accessor => group 42 .both ["accessor"]
  | .static_block => group 42 .both ["block"]
  | .semicolon_element => group 42 .both ["semicolon"]
  | .variable_statement => group 35 .both ["const", "var", "let", "using", "await_using"]
  | .annotation => group 43 .both ["colon"]
  | .type => group 43 .both ["number", "reference", "conditional"] ++ group 48 .both ["function", "constructor"]
  | .primary_type =>
      group 43 .both ["keyword", "this", "literal", "reference", "group"] ++ group 45 .both ["query"] ++
      group 47 .both ["tuple"] ++ group 48 .both ["this_predicate", "asserts"] ++
      group 49 .both ["object"] ++ group 50 .both ["mapped"] ++
      group 51 .both ["template", "import"] ++
      group 52 .both ["all", "question", "bang", "jsdoc_function"]
  | .keyword_type => group 43 .both
      ["any", "unknown", "string", "number", "bigint", "symbol", "boolean", "undefined", "never", "object", "void"]
  | .this_type => group 43 .both ["this"]
  | .literal_type => group 43 .both
      ["null", "true", "false", "number", "bigint", "string", "template", "negative_number", "negative_bigint"]
  | .type_reference => group 43 .both ["entity", "arguments"]
  | .entity_name => group 43 .both ["head", "qualified", "type_dot"]
  | .qualified_name => group 43 .both ["dot"]
  | .parenthesized_type => group 43 .both ["group"]
  | .type_arguments => group 44 .both ["list"]
  | .type_argument => group 44 .both ["type"]
  | .type_query => group 45 .both ["name", "arguments"]
  | .postfix_type =>
      group 45 .both ["primary", "array", "indexed"] ++ group 52 .both ["nullable", "non_nullable"]
  | .type_operator => group 45 .both ["postfix", "keyof", "unique", "readonly", "infer"]
  | .infer_type => group 46 .both ["parameter", "constraint"]
  | .intersection_type | .union_type => group 46 .both ["leading", "first", "more"]
  | .conditional_type => group 46 .both ["union", "extends"]
  | .tuple_type => group 47 .both ["brackets"]
  | .tuple_element => group 47 .both ["named", "unnamed"]
  | .named_tuple_member => group 47 .both ["name", "rest", "optional"]
  | .tuple_element_type => group 47 .both ["rest", "element"]
  | .rest_type => group 47 .both ["dots"]
  | .optional_type => group 47 .both ["type", "question"]
  | .function_type => group 48 .both ["generic", "parenthesized"]
  | .constructor_type => group 48 .both ["new", "abstract"]
  | .signature_return => group 48 .both ["arrow", "colon"]
  | .type_or_predicate => group 48 .both ["predicate", "type"]
  | .type_predicate => group 48 .both ["name", "this"]
  | .asserts_predicate => group 48 .both ["name", "this", "is"]
  | .jsdoc_all_type => group 52 .both ["star"]
  | .jsdoc_question_type => group 52 .both ["unknown", "nullable"]
  | .jsdoc_non_nullable_type => group 52 .both ["bang"]
  | .jsdoc_function_type => group 52 .both ["signature", "reference"]
  | .jsdoc_parameters => group 52 .both ["list"]
  | .jsdoc_parameter => group 52 .both ["unnamed", "this", "new"]
  | .jsdoc_parameter_type => group 52 .both ["namepath", "type", "variadic", "optional"]
  | .jsdoc_namepath_type => group 52 .both ["module"]
  | .declaration => group 34 .both ["statement"]
  | .type_alias_declaration => group 53 .both ["alias"]
  | .type_alias_body => group 53 .both ["intrinsic", "type"]
  | .interface_declaration => group 53 .both ["interface"]
  | .heritage_clause => group 41 .both ["extends", "implements"]
  | .heritage_element => group 41 .both ["base"]
  | .expression => group 31 .both ["assignment", "comma"]
  | .assignment_expression => group 31 .both ["arrow", "conditional", "assign", "yield"]
  | .yield_expression => group 31 .both ["bare", "value", "delegate"]
  | .assignment_operator => group 31 .both
      ["equal", "plus", "minus", "star", "power", "slash", "percent", "left_shift", "right_shift",
       "unsigned_right_shift", "ampersand", "bar", "caret", "logical_and", "logical_or", "nullish"]
  | .arrow_function =>
      group 33 .both ["generic", "simple", "async_simple", "parenthesized", "async_parenthesized", "async_generic"]
  | .conditional_expression => group 31 .both ["binary", "ternary"]
  | .logical_or => group 30 .both ["operand", "or", "nullish"]
  | .logical_and | .bitwise_and => group 30 .both ["operand", "and"]
  | .bitwise_or => group 30 .both ["operand", "or"]
  | .bitwise_xor => group 30 .both ["operand", "xor"]
  | .equality => group 30 .both ["operand", "equal", "not_equal", "strict_equal", "strict_not_equal"]
  | .relational => group 30 .both
      ["operand", "less", "greater", "less_equal", "greater_equal", "instanceof", "in", "as", "satisfies",
       "after_power", "after_multiply", "after_divide", "after_remainder", "after_plus", "after_minus",
       "after_left_shift", "after_right_shift", "after_unsigned_right_shift"]
  | .shift => group 30 .both ["operand", "right", "left", "unsigned_right"]
  | .additive => group 30 .both ["operand", "plus", "minus"]
  | .multiplicative => group 30 .both ["operand", "divide", "multiply", "remainder"]
  | .exponentiation_expression => group 29 .both ["unary", "power"]
  | .unary_expression =>
      group 29 .both ["update", "plus", "minus", "tilde", "not", "delete", "typeof", "void", "await"] ++
      group 29 .ts ["assertion"] ++ group 65 .tsx ["jsx"]
  | .await_expression => group 29 .both ["operand"]
  | .update_expression => group 29 .both
      ["operand", "pre_increment", "pre_decrement", "post_increment", "post_decrement"] ++
      group 65 .tsx ["jsx"]
  | .left_hand_side =>
      group 27 .both ["primary", "non_null", "optional"] ++
      group 26 .both ["property", "call", "super", "element", "import", "import_meta"] ++
      group 25 .both ["tagged"] ++ group 28 .both ["instantiation"]
  | .primary_expression =>
      group 22 .both ["name", "integer", "bigint", "string", "regex", "group"] ++ group 61 .tsx ["jsx"] ++
      group 22 .both ["literal", "private", "this", "super"] ++
      group 23 .both ["array", "object"] ++ group 25 .both ["template"] ++
      group 26 .both ["new", "new_target"] ++ group 40 .both ["function"] ++ group 41 .both ["class"]
  | .array_literal => group 23 .both ["brackets"]
  | .array_elements => group 23 .both ["list"]
  | .array_element => group 23 .both ["assignment", "spread", "elision"]
  | .spread_element => group 23 .both ["dots"]
  | .object_literal => group 23 .both ["braces"]
  | .property_list => group 23 .both ["list"]
  | .property => group 23 .both ["assignment", "shorthand", "default", "spread", "method", "getter", "setter"]
  | .property_name => group 23 .both ["name", "private", "number", "bigint", "string", "computed"]
  | .computed_name => group 23 .both ["brackets"]
  | .binding_name => group 24 .both ["identifier", "array", "object"]
  | .array_binding_pattern => group 24 .both ["brackets"]
  | .object_binding_pattern => group 24 .both ["braces"]
  | .binding_element => group 24 .both ["item", "elision"]
  | .binding_property => group 24 .both ["shorthand", "renamed"]
  | .rest_binding => group 24 .both ["dots"]
  | .initializer => group 24 .both ["equal"]
  | .template_expression | .tagged_template => group 25 .both ["literal", "substituted"]
  | .template_span | .tagged_template_span => group 25 .both ["expression", "middle", "tail"]
  | .arguments => group 26 .both ["parentheses"]
  | .argument => group 26 .both ["assignment", "spread"]
  | .member_expression =>
      group 26 .both ["primary", "property", "element"] ++ group 25 .both ["tagged"] ++
      group 27 .both ["non_null"] ++ group 28 .both ["instantiation"]
  | .new_expression => group 26 .both ["constructor", "arguments"]
  | .property_access => group 26 .both ["name", "private"]
  | .element_access => group 26 .both ["brackets"]
  | .optional_chain => group 27 .both ["start", "property", "element", "call", "tagged", "non_null"]
  | .optional_suffix =>
      group 27 .both ["property", "element", "call", "tagged"] ++
      group 28 .both ["generic_call", "generic_tagged"]
  | .type_arguments_in_expression =>
      group 28 .both ["list", "call", "template", "line_break", "binary", "boundary"]
  | .literal => group 22 .both ["null", "true", "false", "number", "bigint", "string", "regex"]
  | .identifier_reference | .binding_identifier | .label_identifier | .property_identifier =>
      group 22 .both ["name"]
  | .private_name => group 22 .both ["hash"]
  | .this_expression => group 22 .both ["keyword"]
  | .super_keyword => group 22 .both ["token"]
  | .super_expression => group 22 .both ["call", "property", "element"]
  | .import_head => group 22 .both ["arguments", "angle"]
  | .identifier_or_keyword => group 22 .both ["name", "hash"]
  | .meta_property => group 26 .both ["new", "import"]
  | .jsx_self_closing_element => group 61 .tsx ["tag"]
  | .jsx_tag_name => group 60 .tsx ["identifier", "this", "namespace", "member"]
  | .jsx_member_name => group 60 .tsx ["dot"]
  | .jsx_namespaced_name => group 60 .tsx ["colon"]
  | .jsx_attribute_name => group 60 .tsx ["identifier", "namespace"]
  | .jsx_opening_element => group 61 .tsx ["head", "open", "self_closing"]
  | .jsx_closing_element => group 61 .tsx ["tag"]
  | .jsx_attributes => group 62 .tsx ["list"]
  | .jsx_attribute_value => group 62 .tsx ["string", "expression", "element", "fragment"]
  | .jsx_spread_attribute => group 62 .tsx ["spread"]
  | .jsx_expression => group 63 .tsx ["container"]
  | .jsx_spread_child => group 63 .tsx ["spread"]
  | .jsx_child => group 63 .tsx ["text", "whitespace", "expression", "spread", "element", "fragment"]
  | .jsx_element => group 64 .tsx ["tag"]
  | .jsx_fragment => group 64 .tsx ["fragment"]
  | .jsx_opening_fragment => group 64 .tsx ["open"]
  | .jsx_closing_fragment => group 64 .tsx ["close"]
  | .jsx_children => group 63 .tsx ["list"]
  | .jsx_attribute => group 62 .tsx ["expression", "name", "value"]
  | .type_assertion => group 29 .ts ["angle"]
  | .type_parameter => group 44 .both ["plain", "constrained", "modifiers", "expression", "default"]
  | .type_parameters => group 44 .both ["list"]
  | .parameter_list => group 39 .both ["parameters"]
  | .parameter => group 39 .both ["this", "binding", "modifiers", "optional", "annotation", "default"]
  | .this_parameter => group 39 .both ["this"]
  | .rest_parameter => group 39 .both ["dots"]
  | .call_signature => group 39 .both ["call", "construct"]
  | .modifier => group 41 .both
      ["abstract", "accessor", "async", "const", "declare", "default", "export", "in",
       "out", "override", "private", "protected", "public", "readonly", "static"]
  | .modifier_list => group 41 .both ["keywords"]
  | .decorator_list => group 41 .both ["decorators"]
  | .decorator => group 41 .both ["at"]
  | .decorator_expression => group 41 .both ["operand"]
  | .type_member_terminator => group 49 .both ["comma", "semicolon"]
  | .type_literal => group 49 .both ["braces"]
  | .type_member_list => group 49 .both ["list"]
  | .type_member => group 49 .both ["signature", "modifiers", "accessor", "index", "named"]
  | .named_signature => group 49 .both ["name", "optional", "property", "method"]
  | .index_signature => group 49 .both ["brackets"]
  | .index_parameters => group 49 .both ["brackets"]
  | .accessor_signature =>
      group 49 .both ["getter", "setter"] ++ group 40 .both ["getter_body", "setter_body"]
  | .mapped_type => group 50 .both ["braces"]
  | .mapped_type_parameter => group 50 .both ["in"]
  | .readonly_modifier => group 50 .both ["readonly", "plus", "minus"]
  | .optional_modifier => group 50 .both ["question", "plus", "minus"]
  | .remap => group 50 .both ["as"]
  | .template_literal_type => group 51 .both ["substituted"]
  | .template_type_span => group 51 .both ["type", "middle", "tail"]
  | .import_type => group 51 .both ["plain", "typeof"]
  | .import_type_body => group 51 .both ["parentheses", "qualifier", "arguments"]
  | .import_type_attributes => group 51 .both ["options"]
  | .import_attributes => group 51 .both ["with_colon", "assert_colon"]
  | .attribute_entry => group 51 .both ["name", "string"]
  | .concise_body => group 33 .both ["expression", "block"]
  | .duplicate_jsx_attribute => group 70 .tsx ["repeated_name"]
  | .jsdoc_type_check => group 70 .both ["documentation_only", "prefix", "postfix", "dotted_arguments"]
  | .enum_member_check => group 68 .both ["private_name"]
  | .regex_pattern => group 71 .both ["expected", "unexpected", "minimum", "order", "repeat"]
  | .regex_flag => group 72 .both ["unknown", "duplicate", "conflict", "toggle", "minus"]
  | .regex_group => group 72 .both
    ["name", "duplicate_name", "reference", "unknown_name", "unknown_index", "no_capture"]
  | .regex_escape => group 72 .both
    ["control", "identity", "octal", "class_octal", "class_decimal", "unicode", "hex", "end",
     "scalar", "brace"]
  | .regex_class => group 73 .both
    ["endpoint", "reversed", "complement", "mixed", "operand", "string_atom", "string_brace",
     "reserved"]
  | .regex_property => group 73 .both
    ["name_missing", "name_invalid", "value_missing", "value_invalid", "lone_missing",
     "strings", "lone_invalid", "mode", "braces"]
  | .import_clause_check => group 70 .both
    ["type_default", "defer_default", "defer_named", "type_import", "type_export", "type_alias",
     "string_export", "declare"]
  | .import_argument => group 70 .both ["module", "type", "call_type", "arity", "spread"]
  | .attribute_check => group 70 .both
    ["string", "count", "key", "mode", "type_only", "value_only", "obsolete"]
  | .dynamic_name => group 70 .both
    ["enum_member", "class_field", "interface_member", "type_member", "ambient_method", "overload"]
  | .form_check => group 70 .both
    ["import_modifier", "assignment_modifier", "object_accessor", "type_accessor", "unblocked_type",
     "arrow_line_break", "empty_branch", "catch_initializer", "unnamed_class", "const_assertion",
     "private_property", "private_method"]
  | .ambient_check => group 70 .ts ["declare"] ++
    group 70 .both ["implementation", "statement", "initializer", "constant", "redundant", "assignment"]
  | .ambient_module_check => group 70 .both
    ["quoted", "global", "augmentation", "relative", "nested", "exported", "pattern",
     "relative_reference", "augmentation_import", "augmentation_export"]
  | .module_placement => group 70 .both
    ["import", "export", "assignment", "default", "namespace", "module", "keyword"]
  | .namespace_check => group 70 .both
    ["external_import", "reexport", "local_export", "assignment", "default", "nested", "script",
     "declaration"]
  | .angle_list => group 70 .both ["empty_parameters", "empty_arguments", "trailing_arguments"]
  | .generic_parameter => group 70 .both
    ["required", "constraint", "reserved", "duplicate", "modifier", "variance", "constant",
     "repeated", "order"]
  | .tuple_check => group 70 .both
    ["required", "repeated_rest", "optional_after_rest", "optional_rest", "trailing_optional",
     "misplaced_rest"]
  | .type_context => group 70 .both ["mapped_member", "mapped_property", "infer"]
  | .index_check => group 70 .both
    ["modifier", "arity", "trailing_comma", "rest", "parameter_modifier", "optional",
     "initializer", "untyped", "result"]
  | .type_operator_check => group 70 .both
    ["readonly", "symbol", "binding", "variable", "constant", "class_property", "property",
     "placement"]
  | .predicate_check => group 70 .both ["placement", "rest", "binding", "missing"]
  | .reserved_type_name => group 70 .both ["class", "enum", "interface", "alias"]
  | .member_modifier => group 69 .both
    ["constant", "readonly", "accessor", "abstract", "type_member", "class_member",
     "module_member"]
  | .class_member_check => group 69 .both ["prototype", "accessor_abstract", "accessor_visibility"]
  | .overload_check => group 69 .both
    ["visibility", "optional", "abstract", "static", "name", "constructor", "missing",
     "consecutive", "multiple_constructors", "multiple_functions", "export", "ambient"]
  | .field_check => group 69 .both
    ["constructor_name", "optional_accessor", "interface_initializer", "type_initializer",
     "definite_initializer", "definite_type", "definite_context", "abstract_initializer"]
  | .modifier_check => group 69 .both
    ["illegal", "duplicate", "visibility", "order", "conflict", "namespace_default",
     "abstract_owner", "private_visibility", "private_modifier", "async_owner", "async_ambient",
     "constructor", "parameter"]
  | .decorator_check => group 69 .both ["placement", "overload", "export_sides", "expression"]
  | .parameter_check => group 69 .both
    ["rest_last", "rest_comma", "rest_optional", "rest_initializer", "optional_initializer",
     "required_after_optional", "binding_optional", "bodyless_default"]
  | .receiver_check => group 69 .both ["placement", "constructor", "arrow", "accessor"]
  | .parameter_property => group 69 .both ["owner", "name", "pattern", "rest"]
  | .parameter_default => group 69 .both ["await", "yield"]
  | .accessor_check => group 69 .both
    ["type_parameters", "getter_arity", "setter_arity", "setter_return", "setter_rest",
     "setter_optional", "setter_default", "missing_body", "abstract_body", "constructor_name"]
  | .constructor_check => group 69 .both ["type_parameters", "return_type"]
  | .method_check => group 69 .both
    ["object_modifiers", "optional", "definite", "missing_body", "abstract_body",
     "generator_name"]
  | .generator_check => group 69 .both ["ambient", "missing_body"]
  | .await_check => group 69 .both ["context", "static", "script"]
  | .class_private => group 69 .both ["static_instance", "duplicate"]
  | .heritage_check => group 69 .both
    ["repeat_extends", "late_extends", "repeat_implements", "interface_implements",
     "multiple_bases", "empty", "trailing_comma", "implements_name", "extends_name",
     "invalid_import"]
  | .yield_check => group 69 .both ["context"]
  | .assignment_target => group 68 .both ["invalid", "optional"]
  | .update_target => group 68 .both ["invalid", "optional"]
  | .loop_target => group 68 .both ["invalid", "optional"]
  | .operator_check => group 68 .both
    ["coalescing", "optional_tag", "delete_operand", "delete_private"]
  | .meta_check => group 68 .both ["wrong_name", "defer_call", "new_target"]
  | .private_check => group 68 .both ["constructor", "outside_class", "position"]
  | .super_check => group 68 .both ["computed", "call", "member", "base"]
  | .rest_pattern => group 68 .both ["last", "comma", "renamed", "initializer"]
  | .spread_pattern => group 68 .both
    ["last_array", "last_object", "initializer", "nested", "target", "optional"]
  | .object_check => group 68 .both
    ["cover_default", "duplicate_data", "duplicate_method", "duplicate_accessor", "conflict",
     "optional", "definite", "private_name", "bigint_name", "computed_comma"]
  | .variable_context => group 68 .both
    ["unblocked", "resource_modifiers", "await_using", "static_resource"]
  | .directives => group 67 .both ["non_simple_parameter", "directive_statement"]
  | .strict_names => group 67 .both
    ["reserved", "contextual", "restricted", "with_statement", "delete_identifier",
     "labelled_declaration"]
  | .control_flow => group 67 .both
    ["unbound_break", "unbound_continue", "cross_function", "return_outside", "static_return",
     "setter_value"]
  | .labels => group 67 .both ["duplicate", "break_target", "continue_target"]
  | .loop_head => group 67 .both
    ["multiple_declarations", "initializer", "annotation", "async_name", "await_context",
     "static_await", "destructured_in"]
  | .switch => group 67 .both ["duplicate_default"]
  | .throw => group 67 .both ["line_break"]
  | .variable_list => group 68 .both
    ["empty", "trailing_comma", "resource_in", "ambient_resource", "case_resource"]
  | .variable_binding => group 68 .both
    ["missing_initializer", "destructuring", "resource_pattern", "definite_initializer",
     "definite_type", "definite_context", "let_name"]
  | .jsx_check => group 70 .tsx ["empty_attribute", "comma_expression"]
  | .angle_check => group 70 .ts ["assertion", "arrow"]
  | .pragma => group 59 .both ["reference", "amd_module", "amd_dependency"]
  | .reference_directive => group 59 .both ["no_default_lib", "types", "lib", "path", "invalid"]
  | .amd_directive => group 59 .both ["module", "dependency"]
  | .external_module_indicator => group 59 .both ["explicit", "import_meta", "script"]
  | .reparse_module => group 59 .both ["retain", "replace"]
  | .source_file => group 59 .both ["single", "reparsed"]

theorem Rule.valid (r : Rule) :
    r.alts.isEmpty = false ∧ (r.alts.map Entry.label).Nodup := by
  cases r <;> decide +kernel

abbrev Alternative (r : Rule) := {s : String // s ∈ r.alts.map Entry.label}

def Rule.choices (r : Rule) : List (Alternative r) :=
  (r.alts.map Entry.label).attach

theorem Rule.complete (r : Rule) (a : Alternative r) : a ∈ r.choices :=
  List.mem_attach _ _

open Lean in
def catalogue : Nat × List String := by
  run_tac
    let info ← getConstInfoInduct ``Rule
    Elab.Tactic.closeMainGoal `catalogue (toExpr (info.ctors.length, info.ctors.map (·.getString!)))

theorem catalogue_length : catalogue.2.length = catalogue.1 := by decide +kernel

theorem Rule.index_lt (r : Rule) : r.ctorIdx < catalogue.1 := by cases r <;> decide

def Rule.name (r : Rule) : String :=
  catalogue.2[r.ctorIdx]'(by rw [catalogue_length]; exact r.index_lt)

def allRules : List Rule := (List.range catalogue.1).map Rule.ofNat

theorem rules_complete (r : Rule) : r ∈ allRules :=
  List.mem_map.mpr ⟨r.ctorIdx, List.mem_range.mpr r.index_lt, Rule.ofNat_ctorIdx r⟩

def inventory : List (String × Rule) := catalogue.2.zip allRules

end Spec.TypeScript
