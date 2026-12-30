import Proofs.TypeScript.Parser.DriverIndexSignature
import Proofs.TypeScript.Parser.DriverSignatureStart
import Proofs.TypeScript.Parser.DriverClassBody
import Proofs.TypeScript.Parser.DriverClassDefinition
import Proofs.TypeScript.Parser.DriverClassElement
import Proofs.TypeScript.Parser.DriverClassField
import Proofs.TypeScript.Parser.DriverClassSpecial
import Proofs.TypeScript.Parser.DriverObjectFallback
import Proofs.TypeScript.Parser.DriverAccessorStart
import Proofs.TypeScript.Parser.DriverFunctionStart
import Proofs.TypeScript.Parser.DriverTypeAliasStart
import Proofs.TypeScript.Parser.DriverTypeAliasBody
import Proofs.TypeScript.Parser.DriverInitializer
import Proofs.TypeScript.Parser.DriverAssignment
import Proofs.TypeScript.Parser.DriverYieldStart
import Proofs.TypeScript.Parser.DriverModuleBlock
import Proofs.TypeScript.Parser.DriverNamespaceBody
import Proofs.TypeScript.Parser.DriverAmbientModule
import Proofs.TypeScript.Parser.DriverSelection
import Proofs.TypeScript.Parser.DriverTupleOptional
import Proofs.TypeScript.Parser.DriverTupleNamed
import Proofs.TypeScript.Parser.DriverBindingStart
import Proofs.TypeScript.Parser.DriverArrayStart
import Proofs.TypeScript.Parser.DriverObjectStart
import Proofs.TypeScript.Parser.DriverComputedStart
import Proofs.TypeScript.Parser.DriverAngle
import Proofs.TypeScript.Parser.DriverChainEntry
import Proofs.TypeScript.Parser.DriverMemberStart
import Proofs.TypeScript.Parser.DriverAssertion
import Proofs.TypeScript.Parser.DriverUnary
import Proofs.TypeScript.Parser.DriverPower
import Proofs.TypeScript.Parser.DriverConditional
import Proofs.TypeScript.Parser.DriverArrowStart
import Proofs.TypeScript.Parser.DriverConcise
import Proofs.TypeScript.Parser.DriverCallableFunction
import Proofs.TypeScript.Parser.DriverTypeOperator
import Proofs.TypeScript.Parser.DriverTypeDoc
import Proofs.TypeScript.Parser.DriverCallableConstructor
import Proofs.TypeScript.Parser.DriverConditionalTypeStart
import Proofs.TypeScript.Parser.DriverTypeEntry
import Proofs.TypeScript.Parser.DriverTypeSeries
import Proofs.TypeScript.Parser.DriverHeritageClause
import Proofs.TypeScript.Parser.DriverHeritageElement
import Proofs.TypeScript.Parser.DriverInterfaceStart
import Proofs.TypeScript.Parser.DriverInferStart
import Proofs.TypeScript.Parser.DriverTypePostfix
import Proofs.TypeScript.Parser.DriverJSDocFunction
import Proofs.TypeScript.Parser.DriverJSDocList
import Proofs.TypeScript.Parser.DriverJSDocParameter
import Proofs.TypeScript.Parser.DriverJSDocType
import Proofs.TypeScript.Parser.DriverGenericArrowHead
import Proofs.TypeScript.Parser.DriverTypeParameterStart
import Proofs.TypeScript.Parser.DriverParenthesizedHead
import Proofs.TypeScript.Parser.DriverProbeStart
import Proofs.TypeScript.Parser.DriverDecorator
import Proofs.TypeScript.Parser.DriverTypeMember
import Proofs.TypeScript.Parser.DriverTypeMembers
import Proofs.TypeScript.Parser.DriverDecorators
import Proofs.TypeScript.Parser.DriverAnnotation
import Proofs.TypeScript.Parser.DriverThisParameter
import Proofs.TypeScript.Parser.DriverGroupsStart
import Proofs.TypeScript.Parser.DriverPredicate
import Proofs.TypeScript.Parser.DriverModuleSpecifier
import Proofs.TypeScript.Parser.DriverExportValue
import Proofs.TypeScript.Parser.DriverExternal
import Proofs.TypeScript.Parser.DriverModuleReference
import Proofs.TypeScript.Parser.DriverImportEquals
import Proofs.TypeScript.Parser.DriverModuleExport
import Proofs.TypeScript.Parser.DriverModuleImport
import Proofs.TypeScript.Parser.DriverImportType
import Proofs.TypeScript.Parser.DriverTypePredicate
import Proofs.TypeScript.Parser.DriverReturns
import Proofs.TypeScript.Parser.DriverNamedSignature
import Proofs.TypeScript.Parser.DriverPropertyName
import Proofs.TypeScript.Parser.DriverPropertyStart
import Proofs.TypeScript.Parser.DriverBinaryStart
import Proofs.TypeScript.Parser.DriverTemplateStart
import Proofs.TypeScript.Parser.DriverTemplateSpan
import Proofs.TypeScript.Parser.DriverArrayElement
import Proofs.TypeScript.Parser.DriverArrayElements
import Proofs.TypeScript.Parser.DriverArrayLiteral
import Proofs.TypeScript.Parser.DriverCompound
import Proofs.TypeScript.Parser.DriverPrimary
import Proofs.TypeScript.Parser.DriverTypeGroup
import Proofs.TypeScript.Parser.DriverTypePrimary
import Proofs.TypeScript.Parser.DriverTypeQuery
import Proofs.TypeScript.Parser.DriverEnumDeclaration
import Proofs.TypeScript.Parser.DriverEnumMember
import Proofs.TypeScript.Parser.DriverValueJump
import Proofs.TypeScript.Parser.DriverExpressionStatement
import Proofs.TypeScript.Parser.DriverBranch
import Proofs.TypeScript.Parser.DriverWith
import Proofs.TypeScript.Parser.DriverLabelled
import Proofs.TypeScript.Parser.DriverWhile
import Proofs.TypeScript.Parser.DriverForBinding
import Proofs.TypeScript.Parser.DriverFor
import Proofs.TypeScript.Parser.DriverCaseList
import Proofs.TypeScript.Parser.DriverControl
import Proofs.TypeScript.Parser.DriverBlock
import Proofs.TypeScript.Parser.DriverDeclarationAhead
import Proofs.TypeScript.Parser.DriverStatements
import Proofs.TypeScript.Parser.DriverTypeReference
import Proofs.TypeScript.Parser.DriverJsx
import Proofs.TypeScript.Parser.DriverConstructor
import Proofs.TypeScript.Parser.DriverMapped
import Proofs.TypeScript.Parser.DriverMappedParameter
import Proofs.TypeScript.Parser.DriverVariableStatement
import Proofs.TypeScript.Parser.DriverDeclarationList
import Proofs.TypeScript.Parser.DriverVariable
import Proofs.TypeScript.Parser.DriverCommaStart
import Spec.TypeScript.Full.ReadEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private def forward (src : reader.Input) (s : full.Parser) (q : full.Request) (k : rule.Rule) :
    Result (Step × full.Parser) := do
  let (r, t) ← dispatch.read_rule src s q k
  ok (.Done r, t)

private def beginBinary (s : full.Parser) (q : full.Request) (level : binary.Level) :
    Result (Step × full.Parser) := do
  let next ← binary.start s q level
  ok (next, s)

private def beginRule (src : reader.Input) (s : full.Parser) (q : full.Request)
    (fallback : Result (Step × full.Parser)) :
    Rule → Result (Step × full.Parser)
  | .jsx_element => begin_jsx src s q .Element
  | .jsx_fragment => begin_jsx src s q .Fragment
  | .jsx_opening_element => begin_jsx src s q .Opening
  | .jsx_self_closing_element => begin_jsx src s q .Single
  | .jsx_child => begin_jsx src s q .Child
  | .jsx_children => begin_jsx src s q .Children
  | .jsx_attribute => begin_jsx src s q .Attribute
  | .jsx_attributes => begin_jsx src s q .Attributes
  | .jsx_attribute_value => begin_jsx src s q .Value
  | .jsx_expression => begin_jsx src s q .Expression
  | .jsx_spread_attribute => begin_jsx src s q .SpreadAttribute
  | .jsx_spread_child => begin_jsx src s q .SpreadChild
  | .initializer => initializer src s q
  | .assignment_expression => ok (.Call (.Node .YieldExpression) q (.AfterYield q), s)
  | .yield_expression => yield_expression.start src s q
  | .binding_name => ok (.Call (.Node .BindingIdentifier) q (.Retry q .BindingArray), s)
  | .statement => ok (.Call (.Node .EmptyStatement) q (.Retry q .StatementBlock), s)
  | .function_body => ok (.Call (.Node .Block) q .Forward, s)
  | .auto_accessor => ok (.Call (.Node .PropertyDeclaration) q .Forward, s)
  | .iteration_statement => ok (.Call (.Node .WhileStatement) q (.Retry q .IterationDo), s)
  | .namespace_body => named_space.start src s q
  | .ambient_module => ambient.quoted src s q
  | .global_augmentation => ambient.global src s q
  | .module_block => module_block.start src s q
  | .module_declaration => ok (.Call (.Node .NamespaceBody) q (.Retry q .ModuleAmbient), s)
  | .tuple_element_type => ok (.Call (.Node .RestType) q (.Retry q .TupleElement), s)
  | .optional_type => do
    let next ← tuple.optional q
    ok (next, s)
  | .rest_type => tuple.rest src s q
  | .named_tuple_member => tuple_label.named src s q
  | .tuple_element => do
    let next ← tuple_label.element src s q
    ok (next, s)
  | .variable_statement => do
    let next ← variable_statement.start src s.mode q
    ok (next, s)
  | .declaration_list => declarations.start src s q
  | .using_declaration => declarations.using_declaration src s q
  | .await_using_declaration => declarations.await_using src s q
  | .variable_declaration => do
    let next ← variable.start s q
    ok (next, s)
  | .binding_element => binding_element.start src s q
  | .array_binding_pattern => array_binding.start src s q
  | .object_binding_pattern => object_binding.start src s q
  | .computed_name => key.bracket src s q .Computed
  | .property_name => key.property_name src s q
  | .binding_property => do
    let next ← binding_property.start s q
    ok (next, s)
  | .multiplicative => beginBinary s q .Multiplicative
  | .additive => beginBinary s q .Additive
  | .shift => beginBinary s q .Shift
  | .equality => beginBinary s q .Equality
  | .bitwise_and => beginBinary s q .BitwiseAnd
  | .bitwise_xor => beginBinary s q .BitwiseXor
  | .bitwise_or => beginBinary s q .BitwiseOr
  | .logical_and => beginBinary s q .LogicalAnd
  | .logical_or => beginBinary s q .LogicalOr
  | .expression => beginBinary s q .Expression
  | .template_expression => template.start src s q .Ordinary
  | .tagged_template => template.start src s q .Tagged
  | .template_literal_type => template.start src s q .«Type»
  | .template_span => do
    let next ← template.span q .Ordinary
    ok (next, s)
  | .tagged_template_span => do
    let next ← template.span q .Tagged
    ok (next, s)
  | .template_type_span => do
    let next ← template.span q .«Type»
    ok (next, s)
  | .spread_element => array.spread src s q .Element
  | .array_element => array.element src s q
  | .argument => do
    let next ← array.argument q
    ok (next, s)
  | .array_elements => do
    let next ← array.elements s q
    ok (next, s)
  | .array_literal => array.literal src s q .Array
  | .type_alias_declaration => type_alias.start src s q
  | .type_alias_body => type_alias_body.start src s q
  | .jsdoc_function_type => jsdoc.start src s q
  | .jsdoc_parameters => jsdoc_parameters.parameters src s q
  | .jsdoc_parameter => jsdoc_parameters.parameter src s q
  | .jsdoc_parameter_type => do
    let next ← jsdoc_type.start s q
    ok (next, s)
  | .tuple_type => compound.start src s q .Tuple
  | .type_member => do
    let k ← type_member.start q
    ok (k, s)
  | .type_literal => compound.start src s q .Literal
  | .object_literal => array.literal src s q .Object
  | .new_expression => constructor.start src s q
  | .mapped_type => mapped.start src s q
  | .mapped_type_parameter => mapped_parameter.start src s q
  | .remap => mapped_parameter.remap src s q
  | .primary_expression => atom.start src s q
  | .named_signature => do
    let k ← named_signature.start s q
    ok (k, s)
  | .parenthesized_type => type_group.start src s q
  | .primary_type => do
    let next ← type_primary.start q
    ok (next, s)
  | .enum_member => do
    let next ← enumeration.named s q
    ok (next, s)
  | .enum_declaration => enumeration.start src s q
  | .return_statement => jump_value.start src s q false
  | .throw_statement => jump_value.start src s q true
  | .expression_statement => do
    let next ← expression_statement.start src s.mode q
    ok (next, s)
  | .if_statement => branch.start src s q
  | .with_statement => «scoped».with_start src s q
  | .labelled_statement => do
    let next ← «scoped».label s q
    ok (next, s)
  | .while_statement => loops.start src s q false
  | .do_statement => loops.start src s q true
  | .for_binding => do
    let next ← for_binding.start src s.mode q
    ok (next, s)
  | .for_init => do
    let next ← for_binding.initial q
    ok (next, s)
  | .for_statement => for_loop.start src s q
  | .case_clause => control.start src s q .Case
  | .default_clause => control.start src s q .Default
  | .case_block => case_list.start src s q
  | .switch_statement => control.start src s q .Switch
  | .catch_clause => control.start src s q .Catch
  | .finally_clause => control.start src s q .Finally
  | .try_statement => control.start src s q .Try
  | .block => block.start src s q
  | .file => ok (.Call (.Items .StatementList) q .Forward, s)
  | .statement_list => do
    let next ← statements.start s q
    ok (next, s)
  | .statement_list_item => do
    let next ← declaration_ahead.item src s.mode q
    ok (next, s)
  | .exported_declaration => do
    let next ← declaration.grouped s q true
    ok (next, s)
  | .declaration => do
    let next ← declaration_ahead.declaration src s.mode q
    ok (next, s)
  | .type_reference => type_reference.start src s q
  | .type_query => type_query.start src s q
  | .property => array.spread src s q .Property
  | .property_list => do
    let step ← comma.properties src s q
    ok (step, s)
  | .arguments => comma.arguments src s q
  | .element_access => key.bracket src s q .Element
  | .type_argument => do
    let step ← angle.argument src s.mode q
    ok (step, s)
  | .type_arguments => angle.start src s q .«Type»
  | .type_arguments_in_expression => angle.start src s q .Expression
  | .optional_chain => chain.start src s q
  | .optional_suffix => do
    let step ← optional.start s q
    ok (step, s)
  | .member_expression => do
    let step ← member.start s q .Member
    ok (step, s)
  | .left_hand_side => do
    let step ← member.start s q .Left
    ok (step, s)
  | .update_expression => unary.update src s q
  | .await_expression => unary.await_start src s q
  | .type_assertion => unary.assertion src s q
  | .unary_expression => unary.start src s q
  | .exponentiation_expression => do
    let step ← power.start src s q
    ok (step, s)
  | .relational => beginBinary s q .Relational
  | .conditional_expression => do
    let next ← conditional.start s q
    ok (next, s)
  | .arrow_function => arrow.start src s q
  | .concise_body => do
    let next ← concise.start src s.mode q
    ok (next, s)
  | .annotation => annotation.start src s q
  | .parameter => do
    let next ← groups.start s q
    ok (next, s)
  | .this_parameter => this_parameter.start src s q
  | .type_or_predicate => do
    let next ← predicate.start src s q
    ok (next, s)
  | .assert_clause => module_attributes.assertion src s q
  | .module_attributes => module_attributes.start src s q
  | .module_specifier => module_attributes.specifier src s q
  | .export_assignment => export_value.start src s q true
  | .export_default => export_value.start src s q false
  | .external_module_reference => external.start src s q
  | .module_reference => do
    let k ← module_path.start q
    ok (k, s)
  | .import_equals_declaration => import_equals.start src s q
  | .import_declaration => module_import.start src s q
  | .export_declaration => module_export.start src s q
  | .attribute_entry => attribute_entry.start src s q
  | .import_attributes => import_attributes.start src s q
  | .import_type_attributes => import_options.start src s q
  | .import_type_body => import_body.start src s q
  | .import_type => do
    let k ← import_type.start q
    ok (k, s)
  | .type_predicate => type_predicate.simple src s q
  | .asserts_predicate => type_predicate.assertion src s q
  | .signature_return => returns.signature src s q
  | .return_annotation => do
    let next ← returns.annotation src s.mode q
    ok (next, s)
  | .decorator_expression => do
    let next ← decorator.expression q
    ok (next, s)
  | .decorator => decorator.start src s q
  | .decorator_list => do
    let next ← decorators.start s q
    ok (next, s)
  | .type_member_list => do
    let next ← type_members.start src s q
    ok (next, s)
  | .parameter_list => parameter_probe.start src s q
  | .parenthesized_head => do
    let k ← comma.parenthesized q
    ok (k, s)
  | .type_parameter => type_parameter.start src s q
  | .type_parameters => comma.type_parameters src s q
  | .generic_arrow_head => do
    let next ← generic_arrow_head.start src s.mode q
    ok (next, s)
  | .function_type => do
    let next ← callable.function s q
    ok (next, s)
  | .type_operator => type_operator.start src s q
  | .jsdoc_question_type => type_doc.start src s q true
  | .jsdoc_non_nullable_type => type_doc.start src s q false
  | .index_signature => do
    let next ← index_signature.start src s q
    ok (next, s)
  | .index_parameters => comma.index_parameters src s q
  | .call_signature => signature.start src s q
  | .static_block => class_special.block src s q
  | .constructor_declaration => class_special.constructor src s q
  | .property_declaration => do
    let k ← class_field.start s q
    ok (k, s)
  | .class_body => class_body.start src s q
  | .class_declaration => class_definition.declaration src s q
  | .class_expression => class_definition.expression src s q
  | .class_element => do
    let k ← class_element.start q
    ok (k, s)
  | .get_accessor => object_entry.accessor src s q true
  | .set_accessor => object_entry.accessor src s q false
  | .method_declaration => object_entry.method src s q
  | .accessor_signature => accessor_signature.start src s q
  | .function_declaration => functions.start src s q false
  | .function_expression => functions.start src s q true
  | .constructor_type => callable.construct src s q
  | .conditional_type => do
    let next ← conditional_type.start s q
    ok (next, s)
  | .type => do
    let next ← conditional_type.entry src q
    ok (next, s)
  | .intersection_type => type_series.start src s q .Intersection
  | .union_type => type_series.start src s q .Union
  | .heritage_element => do
    let next ← heritage.element src s q
    ok (next, s)
  | .heritage_clause => heritage_clause.start src s q
  | .interface_declaration => interface.start src s q
  | .infer_type => infer.start src s q
  | .postfix_type => do
    let next ← type_postfix.start s q
    ok (next, s)
  | _ => fallback

private theorem enter_eq (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (k : rule.Rule) :
    enter src s q k = (do
      if q.depth = 0#usize then
        let v ← failed .Exhausted
        ok (v, s)
      else
        let i ← q.depth - 1#usize
        if Full.driverRules (rule.decode k) then
          beginRule src s { q with depth := i } (forward src s q k) (rule.decode k)
        else forward src s q k) := by
  cases k <;> rename_i x <;> cases x <;> rfl

private theorem ready {pair : Step × full.Parser} {post : Step × full.Parser → Prop}
    (h : post pair) : ok pair ⦃ next => post next ⦄ := by
  rw [WP.spec_ok]
  exact h

private theorem keep_parser {entry : Result Step} {s : full.Parser}
    {post : Step × full.Parser → Prop} (h : entry ⦃ next => post (next, s) ⦄) :
    (do
      let next ← entry
      ok (next, s)) ⦃ pair => post pair ⦄ := by
  apply WP.spec_bind h
  intro next result
  rw [WP.spec_ok]
  exact result

private theorem beginRule_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (r : Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : EntryContext (specSource src.src) s r q.context ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (children : ∀ input, Children input q.depth.val)
    (fallback : Result (Step × full.Parser)) (active : Full.driverRules r = true) :
    beginRule src s q fallback r ⦃ next t => Delivers src (q.depth.val + 1) (fun v out =>
      dispatch.StagePost (EntryRel (specSource src.src) q.pos.val r) s v out
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) r ctx q.pos.val)) next t ⦄ := by
  have ih := children src
  cases r with
  | jsx_element => exact jsx_element_spec src s q ctx hm hc h h32 ih
  | jsx_fragment => exact jsx_fragment_spec src s q ctx hm hc h h32 ih
  | jsx_opening_element => exact jsx_opening_element_spec src s q ctx hm hc h h32 ih
  | jsx_self_closing_element => exact jsx_self_closing_element_spec src s q ctx hm hc h h32 ih
  | jsx_child => exact jsx_child_spec src s q ctx hm hc h h32 ih
  | jsx_children => exact jsx_children_spec src s q ctx hm hc h h32 ih
  | jsx_attribute => exact jsx_attribute_spec src s q ctx hm hc h h32 ih
  | jsx_attributes => exact jsx_attributes_spec src s q ctx hm hc h h32 ih
  | jsx_attribute_value => exact jsx_attribute_value_spec src s q ctx hm hc h h32 ih
  | jsx_expression => exact jsx_expression_spec src s q ctx hm hc h h32 ih
  | jsx_spread_attribute => exact jsx_spread_attribute_spec src s q ctx hm hc h h32 ih
  | jsx_spread_child => exact jsx_spread_child_spec src s q ctx hm hc h h32 ih
  | initializer => exact initializer_spec src s q ctx hm hc h h32 ih
  | assignment_expression =>
    apply ready
    exact assignment_spec src s q ctx hm hc h h32 ih
  | yield_expression =>
    rw [Full.run_incremental_yield q.depth.val rfl]
    exact yield_expression.start_spec src s q ctx hm hc h h32 ih
  | binding_name =>
    apply ready
    exact binding_name_spec src s q ctx hm hc h ih
  | statement =>
    apply ready
    exact statement_spec src s q ctx hm hc h ih
  | function_body =>
    apply ready
    exact function_body_spec src s q ctx hm hc h ih
  | auto_accessor =>
    apply ready
    exact auto_accessor_spec src s q ctx hm hc h ih
  | iteration_statement =>
    apply ready
    exact iteration_statement_spec src s q ctx hm hc h ih
  | namespace_body => exact named_space.start_spec src s q ctx hm hc h h32 ih
  | ambient_module => exact ambient.quoted_spec src s q ctx hm hc h h32 ih
  | global_augmentation => exact ambient.global_spec src s q ctx hm hc h h32 ih
  | module_block => exact module_block.start_spec src s q ctx hm hc h h32 ih
  | module_declaration =>
    apply ready
    exact module_declaration_spec src s q ctx hm hc h ih
  | tuple_element_type =>
    apply ready
    exact tuple_element_type_spec src s q ctx hm hc h ih
  | optional_type => exact tuple.optional_spec src s q ctx hm hc h h32 ih
  | rest_type => exact tuple.rest_spec src s q ctx hm hc h h32 ih
  | named_tuple_member => exact tuple_label.named_spec src s q ctx hm hc h h32 ih
  | tuple_element =>
    apply keep_parser (s := s) (entry := tuple_label.element src s q)
    exact tuple_label.element_spec src s q ctx hm hc h ih
  | variable_statement =>
    apply keep_parser (s := s) (entry := variable_statement.start src s.mode q)
    exact variable_statement.start_spec src s q ctx hm hc h h32 ih
  | declaration_list => exact declarations.start_spec src s q ctx hm hc h h32 ih
  | using_declaration => exact declarations.using_spec src s q ctx hm hc h h32 ih
  | await_using_declaration => exact declarations.await_using_spec src s q ctx hm hc h h32 ih
  | variable_declaration =>
    apply keep_parser (s := s) (entry := variable.start s q)
    exact variable.start_spec src s q ctx hm hc h h32 ih
  | binding_element => exact binding_element.start_spec src s q ctx hm hc h h32 ih
  | array_binding_pattern => exact array_binding.start_spec src s q ctx hm hc h h32 ih
  | object_binding_pattern => exact object_binding.start_spec src s q ctx hm hc h h32 ih
  | computed_name => exact key.computed_name_spec src s q ctx hm hc h h32 ih
  | property_name => exact key.property_name_spec src s q ctx hm hc h h32 ih
  | binding_property =>
    apply keep_parser (s := s) (entry := binding_property.start s q)
    exact binding_property.start_spec src s q ctx hm hc h h32 ih
  | multiplicative => exact binary.start_spec src s q .Multiplicative ctx hm hc h h32 ih rfl
  | additive => exact binary.start_spec src s q .Additive ctx hm hc h h32 ih rfl
  | shift => exact binary.start_spec src s q .Shift ctx hm hc h h32 ih rfl
  | equality => exact binary.start_spec src s q .Equality ctx hm hc h h32 ih rfl
  | bitwise_and => exact binary.start_spec src s q .BitwiseAnd ctx hm hc h h32 ih rfl
  | bitwise_xor => exact binary.start_spec src s q .BitwiseXor ctx hm hc h h32 ih rfl
  | bitwise_or => exact binary.start_spec src s q .BitwiseOr ctx hm hc h h32 ih rfl
  | logical_and => exact binary.start_spec src s q .LogicalAnd ctx hm hc h h32 ih rfl
  | logical_or => exact binary.start_spec src s q .LogicalOr ctx hm hc h h32 ih rfl
  | expression => exact binary.start_spec src s q .Expression ctx hm hc h h32 ih rfl
  | template_expression => exact template.start_spec src s q .Ordinary ctx hm hc h h32 ih rfl
  | tagged_template => exact template.start_spec src s q .Tagged ctx hm hc h h32 ih rfl
  | template_literal_type => exact template.start_spec src s q .«Type» ctx hm hc h h32 ih rfl
  | template_span => exact template.span_spec src s q .Ordinary ctx hm hc h h32 ih rfl
  | tagged_template_span => exact template.span_spec src s q .Tagged ctx hm hc h h32 ih rfl
  | template_type_span => exact template.span_spec src s q .«Type» ctx hm hc h h32 ih rfl
  | spread_element =>
    exact array.spread_spec src s q .Element ctx hm hc h h32 ih
      (object_entry.fallback_spec src s q ctx hm hc h h32 ih)
  | array_element => exact array.element_spec src s q ctx hm hc h h32 ih
  | argument =>
    apply keep_parser (s := s) (entry := array.argument q)
    exact array.argument_spec src s q ctx hm hc h ih
  | array_elements => exact array.elements_spec src s q ctx hm hc h ih
  | array_literal => exact array.literal_spec src s q .Array ctx hm hc h h32 ih
  | tuple_type => exact compound.start_spec src s q .Tuple ctx hm hc h h32 ih
  | type_member => exact type_member.start_spec src s q ctx hm hc h h32 ih
  | type_literal => exact compound.start_spec src s q .Literal ctx hm hc h h32 ih
  | object_literal => exact array.literal_spec src s q .Object ctx hm hc h h32 ih
  | new_expression => exact constructor.start_spec src s q ctx hm hc h h32 ih
  | mapped_type => exact mapped.start_spec src s q ctx hm hc h h32 ih
  | mapped_type_parameter => exact mapped_parameter.start_spec src s q ctx hm hc h h32 ih
  | remap => exact mapped_parameter.remap_spec src s q ctx hm hc h ih
  | primary_expression => exact atom.start_spec src s q ctx hm hc h h32 ih
  | named_signature => exact named_signature.start_spec src s q ctx hm hc h h32 ih
  | parenthesized_type => exact type_group.start_spec src s q ctx hm hc h h32 ih
  | primary_type => exact type_primary.start_spec src s q ctx hm hc h h32 ih
  | type_alias_declaration => exact type_alias.start_spec src s q ctx hm hc h h32 ih
  | type_alias_body => exact type_alias_body.start_spec src s q ctx hm hc h h32 ih
  | jsdoc_function_type => exact jsdoc.start_spec src s q ctx hm hc h h32 ih
  | jsdoc_parameters => exact jsdoc_parameters.parameters_spec src s q ctx hm hc h ih
  | jsdoc_parameter => exact jsdoc_parameters.parameter_spec src s q ctx hm hc h h32 ih
  | jsdoc_parameter_type =>
    apply keep_parser (s := s) (entry := jsdoc_type.start s q)
    exact jsdoc_type.start_spec src s q ctx hm hc h h32 (children (src.entered q.pos))
  | enum_member =>
    apply keep_parser (s := s) (entry := enumeration.named s q)
    exact enumeration.named_spec src s q ctx hm hc h h32 ih
  | enum_declaration => exact enumeration.start_spec src s q ctx hm hc h h32 ih
  | return_statement => exact jump_value.return_spec src s q ctx hm hc h h32 ih
  | throw_statement => exact jump_value.throw_spec src s q ctx hm hc h h32 ih
  | expression_statement =>
    apply keep_parser (s := s) (entry := expression_statement.start src s.mode q)
    exact expression_statement.start_spec src s q ctx hm hc h h32 ih
  | if_statement => exact branch.start_spec src s q ctx hm hc h h32 ih
  | with_statement => exact «scoped».with_start_spec src s q ctx hm hc h h32 ih
  | labelled_statement =>
    apply keep_parser (s := s) (entry := «scoped».label s q)
    exact «scoped».label_spec src s q ctx hm hc h h32 ih
  | while_statement => exact loops.while_spec src s q ctx hm hc h h32 ih
  | do_statement => exact loops.do_spec src s q ctx hm hc h h32 ih
  | for_binding =>
    apply keep_parser (s := s) (entry := for_binding.start src s.mode q)
    exact for_binding.start_spec src s q ctx hm hc h h32 ih
  | for_init =>
    apply keep_parser (s := s) (entry := for_binding.initial q)
    exact for_binding.initial_spec src s q ctx hm hc h ih
  | for_statement => exact for_loop.start_spec src s q ctx hm hc h h32 ih
  | case_clause => exact control.case_clause_spec src s q ctx hm hc h h32 ih
  | default_clause => exact control.default_clause_spec src s q ctx hm hc h h32 ih
  | case_block => exact case_list.start_spec src s q ctx hm hc h h32 ih
  | switch_statement => exact control.switch_statement_spec src s q ctx hm hc h h32 ih
  | catch_clause => exact control.catch_clause_spec src s q ctx hm hc h h32 ih
  | finally_clause => exact control.finally_clause_spec src s q ctx hm hc h h32 ih
  | try_statement => exact control.try_statement_spec src s q ctx hm hc h h32 ih
  | block => exact block.start_spec src s q ctx hm hc h h32 ih
  | file =>
    apply ready
    exact raw_file_spec src s q ctx hm hc h ih
  | statement_list => exact statements.start_spec src s q ctx hm hc h ih
  | statement_list_item =>
    apply keep_parser (s := s) (entry := declaration_ahead.item src s.mode q)
    exact declaration_ahead.item_spec src s q ctx hm hc h ih
  | exported_declaration =>
    exact declaration.exported_spec src s q ctx hm hc h h32 ih
  | declaration =>
    apply keep_parser (s := s) (entry := declaration_ahead.declaration src s.mode q)
    exact declaration_ahead.declaration_spec src s q ctx hm hc h h32 ih
  | type_reference => exact type_reference.start_spec src s q ctx hm hc h h32 ih
  | type_query => exact type_query.start_spec src s q ctx hm hc h h32 ih
  | property =>
    exact array.spread_spec src s q .Property ctx hm hc h h32 ih
      (object_entry.fallback_spec src s q ctx hm hc h h32 ih)
  | property_list => exact comma.properties_spec src s q ctx hm hc h ih
  | arguments => exact comma.arguments_spec src s q ctx hm hc h ih
  | element_access => exact key.element_access_spec src s q ctx hm hc h h32 ih
  | type_argument =>
    apply keep_parser (s := s) (entry := angle.argument src s.mode q)
    exact angle.argument_spec src s q ctx hm hc h ih
  | type_arguments => exact angle.start_spec src s q .«Type» ctx hm hc h h32 ih
  | type_arguments_in_expression => exact angle.start_spec src s q .Expression ctx hm hc h h32 ih
  | optional_chain => exact chain.start_spec src s q ctx hm hc h h32 ih
  | optional_suffix =>
    apply keep_parser (s := s) (entry := optional.start s q)
    exact optional.start_spec src s q ctx hm hc h h32 ih
  | member_expression => exact member.start_spec src s q .Member ctx hm hc h h32 ih
  | left_hand_side => exact member.start_spec src s q .Left ctx hm hc h h32 ih
  | update_expression => exact unary.update_spec src s q ctx hm hc h h32 ih
  | await_expression => exact unary.await_start_spec src s q ctx hm hc h h32 ih
  | type_assertion => exact unary.assertion_spec src s q ctx hm hc h h32 ih
  | unary_expression => exact unary.start_spec src s q ctx hm hc h h32 ih
  | exponentiation_expression => exact power.start_spec src s q ctx hm hc h h32 ih
  | relational => exact binary.start_spec src s q .Relational ctx hm hc h h32 ih rfl
  | conditional_expression => exact conditional.start_spec src s q ctx hm hc h h32 ih
  | arrow_function => exact arrow.start_spec src s q ctx hm hc h h32 ih
  | concise_body =>
    apply keep_parser (s := s) (entry := concise.start src s.mode q)
    exact concise.start_spec src s q ctx hm hc h ih
  | annotation => exact annotation.start_spec src s q ctx hm hc h h32 ih
  | parameter => exact groups.start_spec src s q ctx hm hc h h32 ih
  | this_parameter => exact this_parameter.start_spec src s q ctx hm hc h h32 ih
  | type_or_predicate =>
    apply keep_parser (s := s) (entry := predicate.start src s q)
    exact predicate.start_spec src s q ctx hm hc h ih
  | assert_clause => exact module_attributes.assertion_spec src s q ctx hm hc h h32 ih
  | module_attributes => exact module_attributes.start_spec src s q ctx hm hc h h32 ih
  | module_specifier => exact module_attributes.specifier_spec src s q ctx hm hc h h32 ih
  | export_assignment => exact export_value.assignment_spec src s q ctx hm hc h h32 ih
  | export_default => exact export_value.default_spec src s q ctx hm hc h h32 ih
  | external_module_reference => exact external.start_spec src s q ctx hm hc h h32 ih
  | module_reference =>
    apply keep_parser (s := s) (entry := module_path.start q)
    exact module_path.start_spec src s q ctx hm hc h h32 ih
  | import_equals_declaration => exact import_equals.start_spec src s q ctx hm hc h h32 ih
  | import_declaration => exact module_import.start_spec src s q ctx hm hc h h32 ih
  | export_declaration => exact module_export.start_spec src s q ctx hm hc h h32 ih
  | attribute_entry => exact attribute_entry.start_spec src s q ctx hm hc h h32 ih
  | import_attributes => exact import_attributes.start_spec src s q ctx hm hc h h32 ih
  | import_type_attributes => exact import_options.start_spec src s q ctx hm hc h ih
  | import_type_body => exact import_body.start_spec src s q ctx hm hc h h32 ih
  | import_type =>
    apply keep_parser (s := s) (entry := import_type.start q)
    exact import_type.start_spec src s q ctx hm hc h h32 ih
  | type_predicate => exact type_predicate.simple_spec src s q ctx hm hc h h32 ih
  | asserts_predicate => exact type_predicate.assertion_spec src s q ctx hm hc h h32 ih
  | signature_return => exact returns.signature_spec src s q ctx hm hc h ih
  | return_annotation =>
    apply keep_parser (s := s) (entry := returns.annotation src s.mode q)
    exact returns.annotation_spec src s q ctx hm hc h ih
  | decorator_expression =>
    apply keep_parser (s := s) (entry := decorator.expression q)
    exact decorator.expression_spec src s q ctx hm hc h ih
  | decorator => exact decorator.start_spec src s q ctx hm hc h h32 ih
  | decorator_list => exact decorators.start_spec src s q ctx hm hc h ih
  | type_member_list => exact type_members.start_spec src s q ctx hm hc h ih
  | parameter_list => exact parameter_probe.start_spec src s q ctx hm hc h h32 ih
  | parenthesized_head =>
    apply keep_parser (s := s) (entry := comma.parenthesized q)
    exact comma.parenthesized_spec src s q ctx hm hc h ih
  | type_parameter => exact type_parameter.start_spec src s q ctx hm hc h h32 ih
  | type_parameters => exact comma.type_parameters_spec src s q ctx hm hc h ih
  | generic_arrow_head =>
    apply keep_parser (s := s) (entry := generic_arrow_head.start src s.mode q)
    exact generic_arrow_head.start_spec src s q ctx hm hc h ih rfl
  | function_type =>
    apply keep_parser (s := s) (entry := callable.function s q)
    exact callable.start_spec src s q ctx hm hc h h32 ih
  | type_operator => exact type_operator.start_spec src s q ctx hm hc h h32 ih
  | jsdoc_question_type =>
    rw [Full.run_incremental_jsdoc_question_type _ rfl]
    exact type_doc.start_spec src s q true ctx hm hc h h32 ih
  | jsdoc_non_nullable_type =>
    rw [Full.run_incremental_jsdoc_non_nullable_type _ rfl]
    exact type_doc.start_spec src s q false ctx hm hc h h32 ih
  | index_signature =>
    apply keep_parser (s := s) (entry := index_signature.start src s q)
    exact index_signature.start_spec src s q ctx hm hc h h32 ih
  | index_parameters => exact comma.index_parameters_spec src s q ctx hm hc h ih
  | call_signature => exact signature.start_spec src s q ctx hm hc h h32 ih
  | static_block => exact class_special.block_spec src s q ctx hm hc h h32 ih
  | constructor_declaration => exact class_special.constructor_spec src s q ctx hm hc h h32 ih
  | property_declaration =>
    apply keep_parser (s := s) (entry := class_field.start s q)
    exact class_field.start_spec src s q ctx hm hc h h32 ih
  | class_body => exact class_body.start_spec src s q ctx hm hc h h32 ih
  | class_declaration => exact class_definition.declaration_spec src s q ctx hm hc h h32 ih
  | class_expression => exact class_definition.expression_spec src s q ctx hm hc h h32 ih
  | class_element =>
    apply keep_parser (s := s) (entry := class_element.start q)
    exact class_element.start_spec src s q ctx hm hc h h32 ih
  | get_accessor => exact object_entry.get_spec src s q ctx hm hc h h32 ih
  | set_accessor => exact object_entry.set_spec src s q ctx hm hc h h32 ih
  | method_declaration => exact object_entry.method_spec src s q ctx hm hc h h32 ih
  | accessor_signature => exact accessor_signature.start_spec src s q ctx hm hc h h32 ih
  | function_declaration => exact functions.declaration_spec src s q ctx hm hc h h32 ih
  | function_expression => exact functions.expression_spec src s q ctx hm hc h h32 ih
  | constructor_type => exact callable.construct_spec src s q ctx hm hc h h32 ih
  | conditional_type => exact conditional_type.start_spec src s q ctx hm hc h h32 ih
  | type => exact conditional_type.entry_spec src s q ctx hm hc h ih
  | intersection_type =>
    rw [Full.run_incremental_intersection_type _ rfl]
    exact type_series.start_spec src s q .Intersection ctx hm hc h h32 ih
  | union_type =>
    rw [Full.run_incremental_union_type _ rfl]
    exact type_series.start_spec src s q .Union ctx hm hc h h32 ih
  | heritage_element =>
    apply keep_parser (s := s) (entry := heritage.element src s q)
    exact heritage.element_spec src s q ctx hm hc h h32 ih
  | heritage_clause => exact heritage_clause.start_spec src s q ctx hm hc h h32 ih
  | interface_declaration => exact interface.start_spec src s q ctx hm hc h h32 ih
  | infer_type => exact infer.start_spec src s q ctx hm hc h h32 ih
  | postfix_type =>
    apply keep_parser (s := s) (entry := type_postfix.start s q)
    exact type_postfix.start_spec src s q ctx hm hc h h32 ih
  | _ => contradiction

theorem enter_spec (src : reader.Input) (h32 : U32.max < Usize.max) (d : Nat) : Children src d := by
  induction d generalizing src with
  | zero =>
    intro s q k ctx hd hm hc h
    refine ⟨ctx, hm, hc, h, ?_, fun _ _ => id⟩
    intro a known
    have fresh := src.seeing_fresh known
    unfold Answer
    have hz : q.depth = 0#usize := UScalar.eq_of_val_eq hd
    rw [enter_eq, ite_eq_left hz, failed, Std.bind_ok, WP.spec_ok, hd]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | succ d ih =>
    intro s q k ctx hd hm hc h
    refine ⟨ctx, hm, hc, h, ?_, fun _ _ => id⟩
    intro a known
    have fresh := src.seeing_fresh known
    unfold Answer
    have hn : q.depth ≠ 0#usize := by scalar_tac
    rw [enter_eq, ite_eq_right hn]
    step as ⟨i, hi⟩
    by_cases active : Full.driverRules (rule.decode k) = true
    · have eq : i.val = d := by scalar_tac
      rw [ite_eq_left active, hd, ← eq]
      exact beginRule_spec (src.seeing a) s { q with depth := i } _ ctx hm hc h h32 (eq.symm ▸ ih) _ active
    rw [ite_eq_right active, Full.Read.forward_answer (extra := Full.driverRules) _ _ _ _ _ active, forward]
    have projected := EntryContext.inactive hc active
    apply WP.spec_bind (dispatch.read_rule_entry_spec (src.seeing a) s q k ctx hm projected h h32)
    rintro ⟨v, t⟩ result
    simp
    exact Delivers.done result

theorem probe_incremental_input_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src.src) s (rule.decode k) q.context ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental_input src s q k ⦃ r out =>
      dispatch.StagePost (dispatch.ValueRel (specSource src.src)) s r out
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          q.depth.val (rule.decode k) ctx q.pos.val) ⦄ := by
  apply WP.spec_mono (Delivers.run (enter_spec src h32 q.depth.val s q k ctx rfl hm hc h))
  rintro ⟨r, out⟩ post
  exact dispatch.StagePost.value (owner := rule.decode k) post

theorem probe_incremental_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k ⦃ r out =>
      dispatch.StagePost (dispatch.ValueRel (specSource src)) s r out
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          q.depth.val (rule.decode k) ctx q.pos.val) ⦄ := by
  rw [probe_incremental]
  simpa only [reader.Input.run_plain] using
    probe_incremental_input_spec ⟨src, none, none, none⟩ s q k ctx hm hc h h32

private theorem completed {α : Type} {src : Source} {s out : full.Parser} {r : Reply}
    {a b : Initial.Reply α} (grows : Initial.PendingStable a b)
    (h : dispatch.StagePost (dispatch.ValueRel src) s r out a)
    (done : ∀ k, r ≠ .Err (.Pending k)) :
    dispatch.StagePost (dispatch.ValueRel src) s r out b := by
  rcases grows with ⟨k, rfl⟩ | rfl
  · obtain ⟨ext, post⟩ := h
    cases r with
    | Ok p =>
      obtain ⟨_, _, _, impossible, _⟩ := post
      contradiction
    | Err err =>
      cases err with
      | Pending d => exact False.elim (done d rfl)
      | Parse e =>
        cases e
        case TooLarge => exact ⟨ext, post⟩
        case Miss => exact False.elim (by cases post.2)
        all_goals cases post
  · exact h

theorem probe_incremental_input_full (src : reader.Input) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src.src) s (rule.decode k) q.context ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental_input src s q k ⦃ r out => (∀ d, r ≠ .Err (.Pending d)) →
      dispatch.StagePost (dispatch.ValueRel (specSource src.src)) s r out
        (Full.Read.run Full.grammar src.spec q.depth.val (rule.decode k) ctx q.pos.val) ⦄ := by
  apply WP.spec_mono (probe_incremental_input_spec src s q k ctx hm hc h h32)
  rintro ⟨r, out⟩ post done
  exact completed (Full.Read.run_stable (Full.incremental_unrestrict Full.driverRules) _ _ _ _ _) post done

theorem probe_incremental_full (src : Slice U8) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k ⦃ r out => (∀ d, r ≠ .Err (.Pending d)) →
      dispatch.StagePost (dispatch.ValueRel (specSource src)) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val (rule.decode k) ctx q.pos.val) ⦄ := by
  rw [probe_incremental]
  simpa only [reader.Input.run_plain] using
    probe_incremental_input_full ⟨src, none, none, none⟩ s q k ctx hm hc h h32

end seedbed_typescript.parser.driver
