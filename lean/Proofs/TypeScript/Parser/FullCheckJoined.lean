import Proofs.TypeScript.Parser.FullCheckAbrupt
import Proofs.TypeScript.Parser.FullCheckContexts
import Proofs.TypeScript.Parser.FullCheckSuspensions
import Proofs.TypeScript.Parser.FullCheckVariables
import Proofs.TypeScript.Parser.FullCheckWrites
import Spec.TypeScript.Full.CheckFlowRank
import Proofs.TypeScript.Check.FullTypeHits
import Proofs.TypeScript.Check.FullJSDocTypeCheck
import Proofs.TypeScript.Check.RegexLiteral
import Proofs.TypeScript.Check.FullModuleHits
import Proofs.TypeScript.Check.FullClassHits
import Proofs.TypeScript.Check.FullChoiceDynamicName
import Proofs.TypeScript.Check.FullChoiceFormCheck
import Proofs.TypeScript.Check.FullObjectHits
import Proofs.TypeScript.Parser.FullCheckOpenings
import Proofs.TypeScript.Parser.FullCheckOperator
import Proofs.TypeScript.Parser.FullCheckTuples
import Proofs.TypeScript.Parser.FullCheckIndexGroup
import Spec.TypeScript.Full.CheckJoinedRank
import Spec.TypeScript.Full.CheckJoinedTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack source_file

structure Candidates.Rel (hits : Candidates) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  directives : hits.directives.view = Full.DirectiveCheck.result env v
  names : hits.names.view = Full.StrictCheck.result env v
  abrupt : hits.abrupt.Rel env v
  loopHead : hits.loop_head.Rel env v
  assign : hits.assignment_target.Rel (Full.WriteCheck.invalid.run env v)
    (Full.WriteCheck.optional.run env v)
  update : hits.update_target.Rel (Full.WriteCheck.badUpdate.run env v)
    (Full.WriteCheck.optionalUpdate.run env v)
  loopTarget : hits.loop_target.Rel (Full.LoopCheck.invalid.run env v)
    (Full.LoopCheck.optional.run env v)
  operators : hits.operators.Rel env v
  metaUse : hits.meta.view = Full.MetaCheck.result env v
  privateUse : hits.private_use.view = Full.PrivateCheck.result env v
  superUse : hits.super_use.Rel env v
  signatures : SignatureHits env v hits.parameters hits.receiver hits.property
    hits.accessor
  rest : hits.rest.view = Full.PatternCheck.restRuns env v
  spread : hits.spread.view = Full.PatternCheck.spreadRuns env v
  objects : hits.objects.Rel env v
  resources : hits.resources.view = Full.ResourceCheck.result env v
  waits : hits.waits.view = Full.SuspensionCheck.waitRuns env v
  yields : hits.yields.map specSpan = Full.SuspensionCheck.yielded.run env v
  defaults : hits.defaults.view = Full.SuspensionCheck.defaultRuns env v
  lists : hits.variables.view = Full.VariableCheck.shapeRuns env v
  binding : hits.binding.view = Full.VariableCheck.bindingRuns env v
  methods : MethodHits env v hits.ctor hits.method hits.generator
  classes : ClassHits env v hits.heritage hits.class_private hits.fields hits.decorator
  members : MemberHits env v hits.members
  overload : AllHits hits.overload
    (Full.ChoiceOverloadCheck.group.entries.filterMap (Full.SyntaxCheck.issue env v))
  generics : GenericHits env v hits.generic_parameter hits.reserved_name hits.angles
  tuples : hits.tuples.Rel env v
  types : TypeHits env v hits.type_context hits.predicate hits.type_operator
  indices : hits.indices.Exact (Full.IndexCheck.ranks.filterMap (Full.SyntaxCheck.issue env v))
  modules : ModuleHits env v hits.placement hits.ambient hits.ambient_module hits.namespaces
    hits.import_clause hits.import_argument hits.attributes
  jsdoc : AllHits hits.leaves.jsdoc (Full.JSDocCheck.entries.filterMap (Full.SyntaxCheck.issue env v))
  dialect : Winner hits.leaves.dialect (Full.firstIssue
    ((Full.rankedChecks Full.DialectCheck.active).filterMap (Full.SyntaxCheck.issue env v)))
  dynamicName : AllHits hits.leaves.dynamic_name
    (Full.ChoiceDynamicName.group.entries.filterMap (Full.SyntaxCheck.issue env v))
  form : AllHits hits.leaves.form
    (Full.ChoiceFormCheck.group.entries.filterMap (Full.SyntaxCheck.issue env v))
  regex : Winner hits.leaves.regex (check.regex.log.regexBest env v.node)

def Ending (env : Full.CheckEnv) (v : Full.Visit) (checks : Full.RankedChecks) (last : Full.Best)
    (f : Evaluator) : Prop :=
  ∀ {b a}, Winner b a → f b ⦃ r => Winner r (Full.earlier (Full.runRanked checks env v a) last) ⦄

theorem Ending.start {env : Full.CheckEnv} {v : Full.Visit} {xs : Full.RankedChecks}
    {last : Full.Best} {f : Evaluator} {hit : Option Issue} (left : Implements env v xs f)
    (rel : Winner hit last) : Ending env v xs last (fun best => do
      let x ← f best
      earlier x hit) := by
  intro b a previous
  apply WP.spec_bind (left previous)
  exact fun _ seen => earlier_spec seen rel

theorem Ending.after {env : Full.CheckEnv} {v : Full.Visit} {xs ys : Full.RankedChecks}
    {last : Full.Best} {f g : Evaluator} (right : Ending env v ys last g)
    (left : Implements env v xs f) : Ending env v (xs ++ ys) last (fun best => do
      let x ← f best
      g x) := by
  intro b a previous
  rw [Full.runRanked_append]
  apply WP.spec_bind (left previous)
  exact fun _ seen => right seen

theorem Candidates.Rel.suffix {hits : Candidates} {env : Full.CheckEnv} {v : Full.Visit}
    (rel : hits.Rel env v) :
    ∃ tail, Winner hits.leaves.dialect tail ∧ tail.toList =
      (Full.rankedChecks Full.DialectCheck.active).filterMap (Full.SyntaxCheck.issue env v) :=
  ⟨_, rel.dialect, Full.JoinedCheck.tail_issues env v⟩

theorem merge_local_spec {hits : Candidates} {env : Full.CheckEnv} {v : Full.Visit}
    (rel : hits.Rel env v) :
    Ending env v (Full.rankedChecks Full.FlowCheck.active)
      (check.regex.log.regexBest env v.node) (merge_local hits) := by
  have tail : Implements env v (Full.rankedChecks Full.DialectCheck.active)
      (fun best => earlier best hits.leaves.dialect) := by
    intro b a previous
    rw [Full.runRanked_eq]
    exact earlier_spec previous rel.dialect
  have opening := @openings_spec env v hits rel.directives rel.names
  have jump := @jumps_spec env v _ rel.abrupt
  have start := @abrupt_spec env v _ rel.abrupt
  have loops := @loop_heads_spec env v _ rel.loopHead
  have write := @writes_spec env v hits rel.assign rel.update
  have refs := @loop_targets_spec env v _ rel.loopTarget
  have op := @operators_spec env v _ rel.operators
  have current := @contexts_spec env v hits rel.metaUse rel.privateUse rel.superUse
  have pattern := @patterns_spec env v hits rel.rest rel.spread
  have object := @objects_spec env v _ rel.objects
  have resource := @resources_spec env v hits rel.resources
  have declared := @variables_spec env v hits rel.lists rel.binding
  have tuple := @tuples_spec env v _ rel.tuples
  have idx := @indices_spec env v _ rel.indices
  have signatureGroup : Implements env v Full.FlowCheck.signatures.entries
      (signatures hits) := by
    intro b a previous
    rw [signatures]
    exact rel.signatures.join (suspensions_spec rel.waits rel.yields rel.defaults) previous
  have methodGroup : Implements env v Full.MethodCheck.methods.entries (methods hits) := by
    intro b a previous
    rw [methods]
    exact rel.methods.apply previous
  have generic := @GenericHits.apply env v hits rel.generics
  have classGroup : Implements env v Full.FlowCheck.classes.entries (classes hits) := by
    intro b a previous
    rw [classes]
    exact rel.classes.apply previous
  have memberGroup := @MemberHits.apply env v _ rel.members
  have overloaded : Implements env v Full.ChoiceOverloadCheck.group.entries
      (fun best => earlier best hits.overload) := AllHits.apply rel.overload
  have moduleGroup : Implements env v Full.FlowCheck.modules.entries (modules hits) := by
    intro b a previous
    rw [modules]
    exact rel.modules.apply previous
  have positions : Implements env v Full.TypeCheck.context.entries (type_positions hits) := by
    intro b a previous
    rw [type_positions]
    exact rel.types.pre previous
  have js : Implements env v Full.JSDocCheck.entries (fun best => earlier best hits.leaves.jsdoc) :=
    AllHits.apply rel.jsdoc
  have named : Implements env v Full.ChoiceDynamicName.group.entries
      (fun best => earlier best hits.leaves.dynamic_name) := AllHits.apply rel.dynamicName
  have formed : Implements env v Full.ChoiceFormCheck.group.entries
      (fun best => earlier best hits.leaves.form) := AllHits.apply rel.form
  have finish : Ending env v (Full.JSDocCheck.entries ++
      (Full.rankedChecks Full.DialectCheck.active ++ Full.FlowCheck.late.entries))
      (check.regex.log.regexBest env v.node) (leaves hits.leaves) := by
    intro b a previous
    rw [leaves]
    have t0 := @Ending.after env v _ _ _ _ _ (Ending.start formed rel.regex) named
    have t1 := @Ending.after env v _ _ _ _ _ t0 tail
    exact (@Ending.after env v _ _ _ _ _ t1 js) previous
  have operator : Implements env v Full.ChoiceTypeOperatorCheck.group.entries
      (fun best => earlier best hits.type_operator) := rel.types.post
  rw [Full.FlowCheck.ranked, Full.FlowCheck.tail_entries, member_entries]
  intro b a previous
  rw [merge_local]
  have s0 := @Ending.after env v _ _ _ _ _ finish declared
  have s1 := @Ending.after env v _ _ _ _ _ s0 moduleGroup
  have s2 := @Ending.after env v _ _ _ _ _ s1 operator
  have s3 := @Ending.after env v _ _ _ _ _ s2 idx
  have s4 := @Ending.after env v _ _ _ _ _ s3 positions
  have s5 := @Ending.after env v _ _ _ _ _ s4 tuple
  have s6 := @Ending.after env v _ _ _ _ _ s5 generic
  have between := @Ending.after env v _ _ _ _ _ s6 overloaded
  have s7 := @Ending.after env v _ _ _ _ _ between memberGroup
  have s8 := @Ending.after env v _ _ _ _ _ s7 classGroup
  have s9 := @Ending.after env v _ _ _ _ _ s8 methodGroup
  have s10 := @Ending.after env v _ _ _ _ _ s9 signatureGroup
  have s11 := @Ending.after env v _ _ _ _ _ s10 resource
  have s12 := @Ending.after env v _ _ _ _ _ s11 object
  have s13 := @Ending.after env v _ _ _ _ _ s12 pattern
  have s14 := @Ending.after env v _ _ _ _ _ s13 current
  have s15 := @Ending.after env v _ _ _ _ _ s14 op
  have s16 := @Ending.after env v _ _ _ _ _ s15 refs
  have s17 := @Ending.after env v _ _ _ _ _ s16 write
  have s18 := @Ending.after env v _ _ _ _ _ s17 loops
  have s19 := @Ending.after env v _ _ _ _ _ s18 start
  have s20 := @Ending.after env v _ _ _ _ _ s19 jump
  exact (@Ending.after env v _ _ _ _ _ s20 opening) previous

variable {src : Slice U8} {x : SourceFile}

theorem candidates_spec (all : check_view.Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) (entry : Option Siblings)
    (known : ∀ e, entry = some e → e.Valid src x) :
    Suite.candidates ⟨src, x⟩ h info s entry ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [Suite.candidates]
  apply WP.spec_bind (check.directives.check_directives_using all node hdr path env bytes)
  intro directives directiveHit
  apply WP.spec_bind (check.strict_names.check_strict_names_using all node hdr path env bytes kind
    external)
  intro names nameHit
  apply WP.spec_bind (abrupt_candidates_spec all node hdr path env bytes kind)
  intro abrupt abruptHit
  apply WP.spec_bind (check.loop_head.check_loop_head_using src all node hdr path env bytes kind external)
  intro heads headsHit
  apply WP.spec_bind (check.write.check_assignment_target_using src all node path env bytes kind)
  intro assign assignHit
  apply WP.spec_bind (check.write.check_update_target_using src all node hdr env bytes kind
    (Full.CheckCursor.path fs))
  intro update updateHit
  apply WP.spec_bind (check.reference.check_loop_target_using src all node hdr env bytes kind
    (Full.CheckCursor.path fs))
  intro targets targetsHit
  apply WP.spec_bind (check.operator.check_operator_check_using src all node hdr path env bytes kind)
  intro op opHit
  apply WP.spec_bind (check.meta.check_meta_check_using src all node hdr path env bytes)
  intro metaUse metaHit
  apply WP.spec_bind (check.private_check.check_private_check_using src all node hdr path env bytes)
  intro privateUse privateHit
  apply WP.spec_bind (check.super_check.check_super_check_using all node hdr path env)
  intro superUse superHit
  apply WP.spec_bind (check.pattern.check_rest_pattern_using src all node hdr path env bytes kind)
  intro rest restHit
  apply WP.spec_bind (check.pattern.check_spread_pattern_using src all node hdr path env bytes kind)
  intro spread spreadHit
  apply WP.spec_bind (check.object_check.check_objects_ready all node hdr path env bytes)
  intro object objectHit
  apply WP.spec_bind (check.variable_context.check_variable_context_using src all node hdr path env
    bytes kind external)
  intro resources resourceHit
  apply WP.spec_bind (check.parameter_check.check_parameter_check_ready all node hdr path env)
  intro parameters hp
  apply WP.spec_bind (check.receiver_check.check_receiver_check_ready all node hdr path env bytes)
  intro receiver hr
  apply WP.spec_bind (check.parameter_property.check_parameter_property_ready all node hdr path env
    bytes)
  intro property ho
  apply WP.spec_bind (check.suspension.check_await_check_using src all node hdr path env bytes kind
    external)
  intro waits waitHit
  apply WP.spec_bind (check.suspension.check_yield_check_using src all node hdr env bytes kind
    (Full.CheckCursor.path fs))
  intro yields yieldHit
  apply WP.spec_bind (check.suspension.check_parameter_default_using src all node hdr path env bytes
    kind)
  intro defaults defaultHit
  apply WP.spec_bind (check.accessor_check.check_accessor_check_ready all node hdr path env bytes)
  intro accessor ha
  have signatures : SignatureHits env ⟨n, Full.CheckCursor.path fs⟩ parameters receiver property
      accessor :=
    ⟨Reports.exact_hits Full.ChoiceParameterCheck.registered hp,
     Reports.exact_hits Full.ChoiceReceiverCheck.registered hr,
     Reports.exact_hits Full.ChoiceParameterProperty.registered ho,
     Reports.exact_hits Full.ChoiceAccessorCheck.registered ha⟩
  apply WP.spec_bind (check.constructor_check.plan.check_constructor_check_using all node hdr env
    (Full.CheckCursor.path fs))
  intro ctor hc
  apply WP.spec_bind (check.method_check.check_method_check_ready all node hdr path env bytes)
  intro method hm
  apply WP.spec_bind (check.generator_check.check_generator_check_ready all node hdr path env hm)
  intro generator hg
  have methods : MethodHits env ⟨n, Full.CheckCursor.path fs⟩ ctor method generator :=
    ⟨Reports.exact_hits Full.ChoiceConstructorCheck.registered hc,
     Reports.exact_hits Full.ChoiceMethodCheck.registered hm,
     Reports.exact_hits Full.ChoiceGeneratorCheck.registered hg⟩
  apply WP.spec_bind (check.heritage_check.check_heritage_check_ready all node hdr path env bytes kind)
  intro heritage hh
  apply WP.spec_bind (check.class_private.check_class_private_ready all node hdr env bytes)
  intro hidden hPrivate
  apply WP.spec_bind (check.field_check.check_fields_ready all node hdr path env bytes kind)
  rintro fields ⟨hField, initialHit⟩
  apply WP.spec_bind (check.decorator_check.check_decorator_check_ready all node hdr path env bytes kind)
  intro decorator hd
  have classes : ClassHits env ⟨n, Full.CheckCursor.path fs⟩ heritage hidden fields
      decorator :=
    ⟨Reports.exact_hits Full.ChoiceHeritageCheck.registered hh,
     Reports.exact_hits Full.ChoiceClassPrivate.registered hPrivate,
     Reports.exact_hits Full.ChoiceFieldCheck.registered hField, initialHit,
     Reports.exact_hits Full.ChoiceDecoratorCheck.registered hd⟩
  have gathered : member_candidates src x h info s ⦃ r =>
      MemberHits env ⟨n, Full.CheckCursor.path fs⟩ r ⦄ := by
    rw [member_candidates]
    apply WP.spec_bind (check.modifier_check.check_modifier_check_ready all node hdr path env)
    intro modifier hModifier
    apply WP.spec_bind (check.member_modifier.check_member_modifier_ready all node hdr path env bytes
      kind)
    intro member hMember
    apply WP.spec_bind (check.class_member_check.check_class_member_check_ready all node hdr path env
      bytes)
    intro pair hPair
    exact (WP.spec_ok _).mpr
      ⟨Reports.exact_hits Full.ChoiceModifierCheck.registered hModifier,
       Reports.exact_hits Full.ChoiceMemberModifier.registered hMember,
       Reports.exact_hits Full.ChoiceClassMemberCheck.registered hPair⟩
  apply WP.spec_bind gathered
  intro grouped_ memberHits
  apply WP.spec_bind (check.overload_check.check_overload_check_ready all node path env bytes kind
    entry known)
  intro overload hOverload
  apply WP.spec_bind (check.generic_parameter.check_generic_parameter_ready all node hdr path env
    bytes kind)
  intro generic hpGeneric
  apply WP.spec_bind (check.reserved_type_name.check_reserved_type_name_ready all node hdr path env
    bytes)
  intro reserved hpReserved
  apply WP.spec_bind (check.angle_list.check_angle_list_ready all node hdr path env bytes kind)
  intro angles hpAngles
  have generics : GenericHits env ⟨n, Full.CheckCursor.path fs⟩ generic reserved angles :=
    ⟨Reports.exact_hits Full.ChoiceGenericParameter.registered hpGeneric,
     Reports.exact_hits Full.ChoiceReservedTypeName.registered hpReserved,
     Reports.exact_hits Full.ChoiceAngleList.registered hpAngles⟩
  apply WP.spec_bind (check.tuple.check_tuple_check_using all node hdr env (Full.CheckCursor.path fs))
  intro tuple tupleHit
  apply WP.spec_bind (check.type_context.check_type_context_ready all node hdr path env bytes kind)
  intro context hctx
  apply WP.spec_bind (check.predicate_check.check_predicate_check_ready all node hdr path env bytes)
  intro pred hpred
  apply WP.spec_bind (index_candidates_spec all node hdr path env)
  intro idx idxHit
  apply WP.spec_bind (check.type_operator_check.check_type_operator_check_ready all node hdr path
    env bytes kind)
  intro operator hop
  apply WP.spec_bind (check.module_placement.check_module_placement_ready all node hdr path env bytes
    kind)
  intro placement hPlacement
  apply WP.spec_bind (check.ambient_check.check_ambient_check_ready all node hdr path env bytes kind)
  intro ambient hAmbient
  apply WP.spec_bind (check.ambient_module_check.check_ambient_module_check_ready all node hdr path
    env bytes kind external)
  intro ambientModule hAmbientModule
  apply WP.spec_bind (check.namespace_check.check_namespace_check_ready all node hdr path env kind
    external)
  intro namespaces hNamespaces
  apply WP.spec_bind (check.import_clause_check.check_import_clause_check_ready all node hdr path env
    bytes kind)
  intro clause hClause
  apply WP.spec_bind (check.import_argument.check_import_argument_ready all node hdr path env bytes
    kind)
  intro argument hArgument
  apply WP.spec_bind (check.attribute_check.check_attribute_check_ready all node hdr path env bytes
    kind)
  intro attributes hAttributes
  have moduleHits : ModuleHits env ⟨n, Full.CheckCursor.path fs⟩ placement ambient
      ambientModule namespaces clause argument attributes :=
    ⟨Reports.exact_hits Full.ChoiceModulePlacement.registered hPlacement,
     Reports.exact_hits Full.ChoiceAmbientCheck.registered hAmbient,
     Reports.exact_hits Full.ChoiceAmbientModuleCheck.registered hAmbientModule,
     Reports.exact_hits Full.ChoiceNamespaceCheck.registered hNamespaces,
     Reports.exact_hits Full.ChoiceImportClauseCheck.registered hClause,
     Reports.exact_hits Full.ChoiceImportArgument.registered hArgument,
     Reports.exact_hits Full.ChoiceAttributeCheck.registered hAttributes⟩
  apply WP.spec_bind (check.variable_list.check_variable_list_using all node hdr path env)
  intro lists variableHit
  apply WP.spec_bind (check.variable_binding.check_variable_binding_using src all node hdr path env
    bytes)
  intro binding bindingHit
  have types : TypeHits env ⟨n, Full.CheckCursor.path fs⟩ context pred operator :=
    ⟨Reports.exact_hits Full.ChoiceTypeContext.registered hctx,
     Reports.exact_hits Full.ChoicePredicateCheck.registered hpred,
     Reports.exact_hits Full.ChoiceTypeOperatorCheck.registered hop⟩
  have gatheredLeaves : leaf_candidates src x h info s ⦃ r =>
      AllHits r.jsdoc (Full.JSDocCheck.entries.filterMap
        (Full.SyntaxCheck.issue env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      Winner r.dialect (Full.firstIssue ((Full.rankedChecks Full.DialectCheck.active).filterMap
        (Full.SyntaxCheck.issue env ⟨n, Full.CheckCursor.path fs⟩))) ∧
      AllHits r.dynamic_name (Full.ChoiceDynamicName.group.entries.filterMap
        (Full.SyntaxCheck.issue env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      AllHits r.form (Full.ChoiceFormCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue env ⟨n, Full.CheckCursor.path fs⟩)) ∧
      Winner r.regex (check.regex.log.regexBest env n) ⦄ := by
    rw [leaf_candidates]
    apply WP.spec_bind (check.jsdoc_type_check.check_jsdoc_type_check_ready all node hdr env bytes kind
      (Full.CheckCursor.path fs))
    intro jsdoc hjsdoc
    apply WP.spec_bind (evaluate_spec all node hdr env bytes kind (Full.CheckCursor.path fs)
      Winner.none)
    intro last lastHit
    rw [Full.runRanked_eq] at lastHit
    apply WP.spec_bind (check.dynamic_name.check_dynamic_name_ready all node hdr path env)
    intro late hName
    apply WP.spec_bind (check.form_check.check_form_check_ready all node hdr path env bytes kind)
    intro form hForm
    apply WP.spec_bind (check.regex.check_regex_using src all node hdr env bytes)
    intro regex regexHit
    exact (WP.spec_ok _).mpr ⟨hjsdoc, lastHit,
      Reports.exact_hits Full.ChoiceDynamicName.registered hName,
      Reports.exact_hits Full.ChoiceFormCheck.registered hForm, regexHit⟩
  apply WP.spec_bind gatheredLeaves
  rintro leafHits ⟨hjsdoc, lastHit, lateName, lateForm, regexHit⟩
  exact (WP.spec_ok _).mpr
    ⟨directiveHit, nameHit, abruptHit, headsHit, assignHit, updateHit, targetsHit, opHit, metaHit, privateHit,
     superHit, signatures, restHit, spreadHit, objectHit, resourceHit, waitHit, yieldHit, defaultHit,
     variableHit, bindingHit, methods, classes, memberHits,
     Reports.exact_hits Full.ChoiceOverloadCheck.registered hOverload, generics, tupleHit, types,
     idxHit, moduleHits, hjsdoc, lastHit, lateName, lateForm, regexHit⟩

theorem latest_spec (memo : Slice Siblings) (depth : Usize) :
    latest memo depth ⦃ r => ∀ e, r = some e → e ∈ memo.val ⦄ := by
  rw [latest]
  split
  · dsimp only
    split
    · step as ⟨i, before⟩
      step as ⟨e, found⟩
      rintro _ ⟨⟩
      rw [found]
      exact List.getElem_mem _
    · exact (WP.spec_ok _).mpr fun _ no => nomatch no
  · exact (WP.spec_ok _).mpr fun _ no => nomatch no

theorem survey_spec (all : check_view.Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : check_view.At (specSource src) x h n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (check_view.projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) {memo : alloc.vec.Vec Siblings}
    (known : check.overload_check.Known src x memo) :
    Suite.survey ⟨src, x⟩ h s memo ⦃ r => (∃ hits, r.1 = some hits ∧
      hits.Rel env ⟨n, Full.CheckCursor.path fs⟩) ∧ check.overload_check.Known src x r.2 ⦄ := by
  rw [Suite.survey]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (check.overload_check.recall_spec all path info known)
  intro memo1 known1
  apply WP.spec_bind path.depth
  intro depth _
  apply WP.spec_bind (latest_spec _ depth)
  intro entry among
  apply WP.spec_bind (candidates_spec all node hdr path env bytes kind external entry
    fun e same => known1 e (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using among e same))
  intro hits rel
  exact (WP.spec_ok _).mpr ⟨⟨hits, rfl, rel⟩, known1⟩

theorem known_empty (src : Slice U8) (x : SourceFile) :
    check.overload_check.Known src x (alloc.vec.Vec.new Siblings) :=
  fun _ no => absurd no List.not_mem_nil

def grouped (src : Slice U8) (x : SourceFile) : Operations :=
  ⟨check_view.next x, fun h s progress => do
    let (found, memo) ← Suite.survey ⟨src, x⟩ h s progress.memo
    match found with
    | none => ok { progress with memo }
    | some hits =>
      let best ← merge_local hits progress.best
      ok { best, memo }⟩

theorem group_sound (all : check_view.Complete (specSource src) x)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) (fresh : env.regexIssue = none) :
    Sound (grouped src x) (check_view.projection (specSource src) x)
      (Full.visitBest Full.syntaxChecks.zipIdx env) (check.overload_check.Known src x) := by
  refine ⟨?_, ?_⟩
  · intro h n c edges node suffix
    exact check_view.next_spec all node suffix
  · intro h n s fs b a node path previous known
    rw [check.regex.log.visit_split env _ fresh]
    apply WP.spec_bind (survey_spec all node path env bytes kind external known)
    rintro ⟨_, memo⟩ ⟨⟨hits, rfl, valid⟩, known1⟩
    apply WP.spec_bind (merge_local_spec valid previous)
    exact fun _ got => (WP.spec_ok _).mpr ⟨got, known1⟩

end seedbed_typescript.parser.full.checked
