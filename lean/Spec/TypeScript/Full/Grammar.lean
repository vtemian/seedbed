import Spec.TypeScript.Closed
import Spec.TypeScript.Full.Rules.AccessorSignature
import Spec.TypeScript.Full.Rules.Array
import Spec.TypeScript.Full.Rules.Arrow
import Spec.TypeScript.Full.Rules.ArrowHead
import Spec.TypeScript.Full.Rules.AttributeEntry
import Spec.TypeScript.Full.Rules.Binding
import Spec.TypeScript.Full.Rules.Branch
import Spec.TypeScript.Full.Rules.CallableType
import Spec.TypeScript.Full.Rules.Chain
import Spec.TypeScript.Full.Rules.Class
import Spec.TypeScript.Full.Rules.ClassConstructor
import Spec.TypeScript.Full.Rules.ClassElement
import Spec.TypeScript.Full.Rules.ClassField
import Spec.TypeScript.Full.Rules.ClassStatic
import Spec.TypeScript.Full.Rules.ConditionalType
import Spec.TypeScript.Full.Rules.Control
import Spec.TypeScript.Full.Rules.Declaration
import Spec.TypeScript.Full.Rules.Decorator
import Spec.TypeScript.Full.Rules.ExportAssignment
import Spec.TypeScript.Full.Rules.ExportDeclaration
import Spec.TypeScript.Full.Rules.Expression
import Spec.TypeScript.Full.Rules.FunctionBody
import Spec.TypeScript.Full.Rules.FunctionDeclaration
import Spec.TypeScript.Full.Rules.FunctionExpression
import Spec.TypeScript.Full.Rules.ImportAttributes
import Spec.TypeScript.Full.Rules.ImportClause
import Spec.TypeScript.Full.Rules.ImportDeclaration
import Spec.TypeScript.Full.Rules.ImportType
import Spec.TypeScript.Full.Rules.IndexSignature
import Spec.TypeScript.Full.Rules.InferType
import Spec.TypeScript.Full.Rules.Iteration
import Spec.TypeScript.Full.Rules.JSDocFunction
import Spec.TypeScript.Full.Rules.JSDocParameter
import Spec.TypeScript.Full.Rules.JSDocType
import Spec.TypeScript.Full.Rules.JsxAttribute
import Spec.TypeScript.Full.Rules.JsxChild
import Spec.TypeScript.Full.Rules.JsxElement
import Spec.TypeScript.Full.Rules.JsxOpening
import Spec.TypeScript.Full.Rules.MappedParts
import Spec.TypeScript.Full.Rules.MappedType
import Spec.TypeScript.Full.Rules.Method
import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Full.Rules.ModuleAttributes
import Spec.TypeScript.Full.Rules.NamedSignature
import Spec.TypeScript.Full.Rules.New
import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.Parameter
import Spec.TypeScript.Full.Rules.Signature
import Spec.TypeScript.Full.Rules.Specifier
import Spec.TypeScript.Full.Rules.Statement
import Spec.TypeScript.Full.Rules.Template
import Spec.TypeScript.Full.Rules.Tuple
import Spec.TypeScript.Full.Rules.TypeArguments
import Spec.TypeScript.Full.Rules.TypeAtoms
import Spec.TypeScript.Full.Rules.TypeMember
import Spec.TypeScript.Full.Rules.TypeParameter
import Spec.TypeScript.Full.Rules.TypePredicate
import Spec.TypeScript.Full.Rules.TypeProbe
import Spec.TypeScript.Full.Rules.TypeQuery
import Spec.TypeScript.Full.Rules.TypeReference
import Spec.TypeScript.Full.Rules.ValueAccessor
import Spec.TypeScript.Full.Rules.Variable
import Spec.TypeScript.Full.Rules.Yield
import Spec.TypeScript.Progress

namespace Spec.TypeScript.Full

open Initial (Grammar Insertion Ranks SemicolonSite Terminator insertion)

def written {r : Rule} (label : Alternative r) : Body r Terminator :=
  .tag label (.map (fun t => .written t.span) (.tok .normal .semicolon))

def inserted {r : Rule} (label : Alternative r) (site : SemicolonSite) (why : Insertion) :
    Body r Terminator :=
  .tag label (.map (fun (p, _) => .inserted p why)
    (.seq .here (.guard (fun _ t => decide (insertion site t = some why)) (.peek .normal))))

def automaticSemicolon : Body .automatic_semicolon Terminator :=
  .choice (inserted ⟨"eof", by decide⟩ .statement .eof)
    (.choice (inserted ⟨"close_brace", by decide⟩ .statement .closeBrace)
      (inserted ⟨"line_break", by decide⟩ .statement .lineBreak))

def terminator : Body .terminator Terminator :=
  .choice (written ⟨"explicit", by decide⟩)
    (.tag ⟨"automatic", by decide⟩ (.ref .automatic_semicolon))

def doWhileTerminator : Body .do_while_terminator Terminator :=
  .choice (.tag ⟨"ordinary", by decide⟩ (.ref .terminator))
    (inserted ⟨"same_line", by decide⟩ .doWhile .doWhile)

def forSeparator : Body .for_separator Terminator := written ⟨"explicit", by decide⟩

def typeMemberTerminator : Body .type_member_terminator Terminator :=
  .choice (.tag ⟨"comma", by decide⟩ (.map (fun t => .written t.span) (.tok .normal .comma)))
    (.tag ⟨"semicolon", by decide⟩ (.ref .terminator))

def sourceElements : Body .file (Initial.Items Node) :=
  .tag ⟨"elements", by decide⟩ (.ref .statement_list)

def grammar : Grammar Value
  | .file => some sourceElements
  | .terminator => some terminator
  | .automatic_semicolon => some automaticSemicolon
  | .do_while_terminator => some doWhileTerminator
  | .for_separator => some forSeparator
  | .type_member_terminator => some typeMemberTerminator
  | .empty_statement => some emptyStatement
  | .expression_statement => some expressionStatement
  | .variable_declaration => some variableDeclaration
  | .definite_assignment => some definiteAssignment
  | .declaration_list => some declarationList
  | .using_declaration => some usingDeclaration
  | .await_using_declaration => some awaitUsingDeclaration
  | .variable_statement => some variableStatement
  | .if_statement => some ifStatement
  | .labelled_statement => some labelledStatement
  | .break_statement => some breakStatement
  | .continue_statement => some continueStatement
  | .return_statement => some returnStatement
  | .throw_statement => some throwStatement
  | .with_statement => some withStatement
  | .debugger_statement => some debuggerStatement
  | .iteration_statement => some iterationStatement
  | .while_statement => some whileStatement
  | .do_statement => some doStatement
  | .for_statement => some forStatement
  | .for_init => some forInit
  | .for_binding => some forBinding
  | .switch_statement => some switchStatement
  | .case_block => some caseBlock
  | .case_clause => some caseClause
  | .default_clause => some defaultClause
  | .try_statement => some tryStatement
  | .catch_clause => some catchClause
  | .finally_clause => some finallyClause
  | .statement => some statement
  | .statement_list_item => some statementListItem
  | .statement_list => some statementList
  | .block => some block
  | .function_body => some functionBody
  | .function_declaration => some functionDeclaration
  | .function_expression => some functionExpression
  | .method_declaration => some methodDeclaration
  | .get_accessor => some getAccessor
  | .set_accessor => some setAccessor
  | .constructor_declaration => some constructorDeclaration
  | .property_declaration => some propertyDeclaration
  | .auto_accessor => some autoAccessor
  | .static_block => some staticBlock
  | .semicolon_element => some semicolonElement
  | .class_body => some classBody
  | .class_declaration => some classDeclaration
  | .class_expression => some classExpression
  | .class_element => some classElement
  | .module_block => some moduleBlock
  | .module_declaration => some moduleDeclaration
  | .namespace_body => some namespaceBody
  | .namespace_segment => some namespaceSegment
  | .ambient_module => some ambientModule
  | .global_augmentation => some globalAugmentation
  | .enum_declaration => some enumDeclaration
  | .enum_member => some enumMember
  | .module_export_name => some moduleExportName
  | .import_specifier => some importSpecifier
  | .export_specifier => some exportSpecifier
  | .named_imports => some namedImports
  | .named_exports => some namedExports
  | .namespace_import => some namespaceImport
  | .named_bindings => some namedBindings
  | .import_clause => some importClause
  | .module_reference => some moduleReference
  | .external_module_reference => some externalModuleReference
  | .import_equals_declaration => some importEqualsDeclaration
  | .import_declaration => some importDeclaration
  | .namespace_export => some namespaceExport
  | .export_clause => some exportClause
  | .export_declaration => some exportDeclaration
  | .export_default => some exportDefault
  | .export_assignment => some exportAssignment
  | .namespace_export_declaration => some namespaceExportDeclaration
  | .exported_declaration => some exportedDeclaration
  | .module_specifier => some moduleSpecifier
  | .module_attributes => some moduleAttributes
  | .assert_clause => some assertClause
  | .declaration => some declaration
  | .type_alias_declaration => some typeAliasDeclaration
  | .type_alias_body => some typeAliasBody
  | .interface_declaration => some interfaceDeclaration
  | .heritage_clause => some heritageClause
  | .heritage_element => some heritageElement
  | .type => some typeRule
  | .function_type => some functionType
  | .constructor_type => some constructorType
  | .conditional_type => some conditionalType
  | .union_type => some unionType
  | .intersection_type => some intersectionType
  | .type_operator => some typeOperator
  | .infer_type => some inferType
  | .postfix_type => some postfixType
  | .primary_type => some primaryType
  | .type_or_predicate => some typeOrPredicate
  | .signature_return => some signatureReturn
  | .type_predicate => some typePredicate
  | .asserts_predicate => some assertsPredicate
  | .tuple_type => some tupleType
  | .tuple_element => some tupleElement
  | .named_tuple_member => some namedTupleMember
  | .tuple_element_type => some tupleElementType
  | .optional_type => some optionalType
  | .rest_type => some restType
  | .jsdoc_all_type => some jsdocAllType
  | .jsdoc_question_type => some jsdocQuestionType
  | .jsdoc_non_nullable_type => some jsdocNonNullableType
  | .jsdoc_function_type => some jsdocFunctionType
  | .jsdoc_namepath_type => some jsdocNamepathType
  | .jsdoc_parameter_type => some jsdocParameterType
  | .jsdoc_parameter => some jsdocParameter
  | .jsdoc_parameters => some jsdocParameters
  | .keyword_type => some keywordType
  | .this_type => some thisType
  | .literal_type => some literalType
  | .parenthesized_type => some parenthesizedType
  | .type_reference => some typeReference
  | .type_query => some typeQuery
  | .entity_name => some entityName
  | .qualified_name => some qualifiedName
  | .type_arguments => some typeArguments
  | .type_parameter => some typeParameter
  | .type_parameters => some typeParameters
  | .modifier => some modifier
  | .modifier_list => some modifierList
  | .decorator_expression => some decoratorExpression
  | .decorator => some decorator
  | .decorator_list => some decoratorList
  | .annotation => some annotation
  | .this_parameter => some thisParameter
  | .rest_parameter => some restParameter
  | .parameter => some parameter
  | .parameter_list => some parameterList
  | .async_arrow_head => some asyncArrowHead
  | .single_parameter => some singleParameter
  | .parenthesized_head => some parenthesizedHead
  | .generic_arrow_head => some genericArrowHead
  | .return_annotation => some returnAnnotation
  | .call_signature => some callSignature
  | .named_signature => some namedSignature
  | .index_parameters => some indexParameters
  | .index_signature => some indexSignature
  | .accessor_signature => some accessorSignature
  | .type_member => some typeMember
  | .type_member_list => some typeMemberList
  | .type_literal => some typeLiteral
  | .mapped_type => some mappedType
  | .mapped_type_parameter => some mappedTypeParameter
  | .remap => some remap
  | .readonly_modifier => some readonlyModifier
  | .optional_modifier => some optionalModifier
  | .type_arguments_in_expression => some typeArgumentsInExpression
  | .type_argument => some typeArgument
  | .literal => some literal
  | .identifier_reference => some identifierReference
  | .binding_identifier => some bindingIdentifier
  | .label_identifier => some labelIdentifier
  | .property_identifier => some propertyIdentifier
  | .private_name => some privateName
  | .this_expression => some thisExpression
  | .super_keyword => some superKeyword
  | .super_expression => some superExpression
  | .import_head => some importHead
  | .identifier_or_keyword => some identifierOrKeyword
  | .meta_property => some metaProperty
  | .primary_expression => some primaryExpression
  | .template_expression => some templateExpression
  | .template_span => some templateSpan
  | .tagged_template => some taggedTemplate
  | .tagged_template_span => some taggedTemplateSpan
  | .template_literal_type => some templateLiteralType
  | .template_type_span => some templateTypeSpan
  | .attribute_entry => some attributeEntry
  | .import_attributes => some importAttributes
  | .import_type_attributes => some importTypeAttributes
  | .import_type_body => some importTypeBody
  | .import_type => some importType
  | .array_literal => some arrayLiteral
  | .array_elements => some arrayElements
  | .array_element => some arrayElement
  | .spread_element => some spreadElement
  | .object_literal => some objectLiteral
  | .property_list => some propertyList
  | .property => some property
  | .computed_name => some computedName
  | .binding_name => some bindingName
  | .array_binding_pattern => some arrayBindingPattern
  | .object_binding_pattern => some objectBindingPattern
  | .binding_element => some bindingElement
  | .binding_property => some bindingProperty
  | .rest_binding => some restBinding
  | .initializer => some initializer
  | .argument => some argument
  | .arguments => some arguments
  | .property_access => some propertyAccess
  | .element_access => some elementAccess
  | .optional_chain => some optionalChain
  | .optional_suffix => some optionalSuffix
  | .member_expression => some memberExpression
  | .new_expression => some newExpression
  | .property_name => some propertyName
  | .jsx_tag_name => some jsxTagName
  | .jsx_member_name => some jsxMemberName
  | .jsx_namespaced_name => some jsxNamespacedName
  | .jsx_attribute_name => some jsxAttributeName
  | .jsx_opening_element => some jsxOpeningElement
  | .jsx_self_closing_element => some jsxSelfClosingElement
  | .jsx_closing_element => some jsxClosingElement
  | .jsx_attributes => some jsxAttributes
  | .jsx_attribute => some jsxAttribute
  | .jsx_attribute_value => some jsxAttributeValue
  | .jsx_spread_attribute => some jsxSpreadAttribute
  | .jsx_expression => some jsxExpression
  | .jsx_spread_child => some jsxSpreadChild
  | .jsx_child => some jsxChild
  | .jsx_children => some jsxChildren
  | .jsx_element => some jsxElement
  | .jsx_fragment => some jsxFragment
  | .jsx_opening_fragment => some jsxOpeningFragment
  | .jsx_closing_fragment => some jsxClosingFragment
  | .left_hand_side => some leftHandSide
  | .update_expression => some updateExpression
  | .await_expression => some awaitExpression
  | .type_assertion => some typeAssertion
  | .unary_expression => some unaryExpression
  | .exponentiation_expression => some exponentiationExpression
  | .multiplicative => some multiplicative
  | .additive => some additive
  | .shift => some shift
  | .relational => some relational
  | .equality => some equality
  | .bitwise_and => some bitwiseAnd
  | .bitwise_xor => some bitwiseXor
  | .bitwise_or => some bitwiseOr
  | .logical_and => some logicalAnd
  | .logical_or => some logicalOr
  | .conditional_expression => some conditionalExpression
  | .assignment_expression => some assignmentExpression
  | .arrow_function => some arrowFunction
  | .concise_body => some conciseBody
  | .yield_expression => some yieldExpression
  | .assignment_operator => some assignmentOperator
  | .expression => some expression
  | _ => none

def ranks : Ranks where
  rank := fun
    | .entity_name | .attribute_entry => 2
    | .type_reference => 3
    | .primary_type => 4
    | .postfix_type => 5
    | .type_operator => 6
    | .intersection_type => 7
    | .union_type => 8
    | .conditional_type => 9
    | .type => 10
    | .type_argument | .optional_type | .type_or_predicate | .template_type_span => 11
    | .type_alias_body => 11
    | .global_augmentation | .module_attributes => 1
    | .module_specifier => 21
    | .jsx_tag_name | .jsx_attribute_name => 1
    | .jsx_element | .jsx_fragment | .jsx_self_closing_element => 1
    | .jsx_child | .jsx_attribute | .jsx_attribute_value => 2
    | .jsx_children | .jsx_attributes => 3
    | .class_expression => 2
    | .class_element => 4
    | .property_declaration => 2
    | .auto_accessor => 3
    | .method_declaration | .get_accessor | .set_accessor => 2
    | .function_body => 1
    | .arrow_function => 2
    | .concise_body => 20
    | .single_parameter | .parenthesized_head | .generic_arrow_head | .return_annotation => 1
    | .for_binding => 2
    | .for_init => 21
    | .iteration_statement => 1
    | .labelled_statement => 1
    | .variable_declaration | .variable_statement => 2
    | .declaration_list => 1
    | .exported_declaration => 2
    | .export_clause => 1
    | .module_reference => 1
    | .named_bindings => 1
    | .import_clause => 2
    | .module_export_name => 2
    | .import_specifier | .export_specifier => 3
    | .module_declaration | .enum_member => 2
    | .declaration => 3
    | .heritage_element => 5
    | .tuple_element_type | .jsdoc_parameter_type => 12
    | .tuple_element | .jsdoc_parameter => 13
    | .terminator | .super_expression | .identifier_or_keyword | .named_tuple_member => 1
    | .type_predicate | .modifier_list | .function_type | .decorator_list | .call_signature => 1
    | .type_parameter | .parameter | .type_member_terminator | .named_signature => 2
    | .index_signature | .mapped_type_parameter | .import_type => 1
    | .type_member => 3
    | .type_member_list => 4
    | .primary_expression => 3
    | .property_name | .binding_name | .property_access => 1
    | .do_while_terminator => 2
    | .left_hand_side | .member_expression => 4
    | .binding_element | .binding_property | .optional_suffix => 2
    | .property => 3
    | .update_expression | .decorator_expression => 5
    | .property_list => 4
    | .unary_expression => 6
    | .exponentiation_expression => 7
    | .multiplicative => 8
    | .additive => 9
    | .shift => 10
    | .relational => 11
    | .equality => 12
    | .bitwise_and => 13
    | .bitwise_xor => 14
    | .bitwise_or => 15
    | .logical_and => 16
    | .logical_or => 17
    | .conditional_expression => 18
    | .assignment_expression => 19
    | .expression | .array_element | .argument => 20
    | .array_elements | .template_span | .tagged_template_span => 21
    | .expression_statement => 21
    | .statement => 22
    | .statement_list_item => 23
    | .statement_list => 24
    | .file => 25
    | _ => 0
  strict := fun
    | .terminator | .automatic_semicolon | .do_while_terminator | .type_member_terminator => false
    | .array_elements | .property_list | .type_member_list | .statement_list | .file => false
    | .jsx_attributes | .jsx_children => false
    | _ => true
  levels := 26
  bound := by intro r; cases r <;> decide

theorem grammar_checked (r : Rule) : ranks.checked grammar r = true := by
  cases r <;> decide +kernel

theorem grammar_closed : Initial.Graph.closed grammar (fun r => (grammar r).isSome) = true := by
  decide +kernel

end Spec.TypeScript.Full
