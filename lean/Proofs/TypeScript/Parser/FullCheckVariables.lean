import Proofs.TypeScript.Parser.FullCheckWrites
import Proofs.TypeScript.Check.FullPattern
import Proofs.TypeScript.Check.FullVariableContext
import Proofs.TypeScript.Check.FullVariableBinding
import Spec.TypeScript.Full.CheckPatternRank
import Spec.TypeScript.Full.CheckResourceRank
import Spec.TypeScript.Full.CheckVariableRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem patterns_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (rest : hits.rest.view = Full.PatternCheck.restRuns env v)
    (spread : hits.spread.view = Full.PatternCheck.spreadRuns env v) :
    Implements env v Full.PatternCheck.entries (patterns hits) := by
  have s0 := @record_slot env v REST_LAST Full.PatternCheck.restLast _
    (by unfold REST_LAST; exact Full.PatternCheck.rest_last_index)
    (congrArg Full.PatternCheck.Rest.last rest)
  have s1 := @record_slot env v REST_COMMA Full.PatternCheck.restTrailing _
    (by unfold REST_COMMA; exact Full.PatternCheck.rest_trailing_index)
    (congrArg Full.PatternCheck.Rest.comma rest)
  have s2 := @record_slot env v REST_RENAMED Full.PatternCheck.renamed _
    (by unfold REST_RENAMED; exact Full.PatternCheck.renamed_index)
    (congrArg Full.PatternCheck.Rest.renamed rest)
  have s3 := @record_slot env v REST_INITIALIZER Full.PatternCheck.restInitializer _
    (by unfold REST_INITIALIZER; exact Full.PatternCheck.rest_initializer_index)
    (congrArg Full.PatternCheck.Rest.initializer rest)
  have s4 := @record_slot env v SPREAD_LAST_ARRAY Full.PatternCheck.lastArray _
    (by unfold SPREAD_LAST_ARRAY; exact Full.PatternCheck.last_array_index)
    (congrArg Full.PatternCheck.Spread.lastArray spread)
  have s5 := @record_slot env v SPREAD_LAST_OBJECT Full.PatternCheck.lastObject _
    (by unfold SPREAD_LAST_OBJECT; exact Full.PatternCheck.last_object_index)
    (congrArg Full.PatternCheck.Spread.lastObject spread)
  have s6 := @record_slot env v SPREAD_INITIALIZER Full.PatternCheck.spreadInitializer _
    (by unfold SPREAD_INITIALIZER; exact Full.PatternCheck.spread_initializer_index)
    (congrArg Full.PatternCheck.Spread.initializer spread)
  have s7 := @record_slot env v SPREAD_NESTED Full.PatternCheck.nested _
    (by unfold SPREAD_NESTED; exact Full.PatternCheck.nested_index)
    (congrArg Full.PatternCheck.Spread.nested spread)
  have s8 := @record_slot env v SPREAD_TARGET Full.PatternCheck.target _
    (by unfold SPREAD_TARGET; exact Full.PatternCheck.target_index)
    (congrArg Full.PatternCheck.Spread.target spread)
  have s9 := @record_slot env v SPREAD_OPTIONAL Full.PatternCheck.optional _
    (by unfold SPREAD_OPTIONAL; exact Full.PatternCheck.optional_index)
    (congrArg Full.PatternCheck.Spread.optional spread)
  intro best answer prior
  rw [patterns]
  have combined := (
    s0.append (s1.append (s2.append (s3.append (s4.append (s5.append (s6.append (s7.append
      (s8.append s9))))))))) prior
  rw [show REST_LAST.val = 46 by unfold REST_LAST; rfl,
    show REST_COMMA.val = 47 by unfold REST_COMMA; rfl,
    show REST_RENAMED.val = 48 by unfold REST_RENAMED; rfl,
    show REST_INITIALIZER.val = 49 by unfold REST_INITIALIZER; rfl,
    show SPREAD_LAST_ARRAY.val = 50 by unfold SPREAD_LAST_ARRAY; rfl,
    show SPREAD_LAST_OBJECT.val = 51 by unfold SPREAD_LAST_OBJECT; rfl,
    show SPREAD_INITIALIZER.val = 52 by unfold SPREAD_INITIALIZER; rfl,
    show SPREAD_NESTED.val = 53 by unfold SPREAD_NESTED; rfl,
    show SPREAD_TARGET.val = 54 by unfold SPREAD_TARGET; rfl,
    show SPREAD_OPTIONAL.val = 55 by unfold SPREAD_OPTIONAL; rfl] at combined
  exact combined

theorem resources_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (rel : hits.resources.view = Full.ResourceCheck.result env v) :
    Implements env v Full.ResourceCheck.entries (resources hits) := by
  have s0 := @record_slot env v VARIABLE_UNBLOCKED Full.ResourceCheck.blockless _
    (by unfold VARIABLE_UNBLOCKED; exact Full.ResourceCheck.blockless_index)
    (congrArg Full.ResourceCheck.Result.unblocked rel)
  have s1 := @record_slot env v RESOURCE_MODIFIERS Full.ResourceCheck.modified _
    (by unfold RESOURCE_MODIFIERS; exact Full.ResourceCheck.modified_index)
    (congrArg Full.ResourceCheck.Result.modifiers rel)
  have s2 := @record_slot env v AWAIT_USING Full.ResourceCheck.awaiting _
    (by unfold AWAIT_USING; exact Full.ResourceCheck.awaiting_index)
    (congrArg Full.ResourceCheck.Result.awaiting rel)
  have s3 := @record_slot env v STATIC_RESOURCE Full.ResourceCheck.staticUsing _
    (by unfold STATIC_RESOURCE; exact Full.ResourceCheck.static_using_index)
    (congrArg Full.ResourceCheck.Result.inStatic rel)
  intro best answer prior
  rw [resources]
  have combined := (
    s0.append (s1.append (s2.append s3))) prior
  rw [show VARIABLE_UNBLOCKED.val = 66 by unfold VARIABLE_UNBLOCKED; rfl,
    show RESOURCE_MODIFIERS.val = 67 by unfold RESOURCE_MODIFIERS; rfl,
    show AWAIT_USING.val = 68 by unfold AWAIT_USING; rfl,
    show STATIC_RESOURCE.val = 69 by unfold STATIC_RESOURCE; rfl] at combined
  exact combined

theorem variables_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (shape : hits.variables.view = Full.VariableCheck.shapeRuns env v)
    (binding : hits.binding.view = Full.VariableCheck.bindingRuns env v) :
    Implements env v Full.VariableCheck.entries («variables» hits) := by
  have s0 := @record_slot env v VARIABLE_EMPTY Full.VariableCheck.empty _
    (by unfold VARIABLE_EMPTY; exact Full.VariableCheck.empty_index)
    (congrArg Full.VariableCheck.Shape.empty shape)
  have s1 := @record_slot env v VARIABLE_TRAILING Full.VariableCheck.trailing _
    (by unfold VARIABLE_TRAILING; exact Full.VariableCheck.trailing_index)
    (congrArg Full.VariableCheck.Shape.trailing shape)
  have s2 := @record_slot env v RESOURCE_IN Full.VariableCheck.resourceIn _
    (by unfold RESOURCE_IN; exact Full.VariableCheck.resource_in_index)
    (congrArg Full.VariableCheck.Shape.resourceIn shape)
  have s3 := @record_slot env v RESOURCE_AMBIENT Full.VariableCheck.ambientUsing _
    (by unfold RESOURCE_AMBIENT; exact Full.VariableCheck.ambient_using_index)
    (congrArg Full.VariableCheck.Shape.ambientUsing shape)
  have s4 := @record_slot env v RESOURCE_CASE Full.VariableCheck.caseUsing _
    (by unfold RESOURCE_CASE; exact Full.VariableCheck.case_using_index)
    (congrArg Full.VariableCheck.Shape.caseUsing shape)
  have s5 := @record_slot env v BINDING_MISSING Full.VariableCheck.missing _
    (by unfold BINDING_MISSING; exact Full.VariableCheck.missing_index)
    (congrArg Full.VariableCheck.Binding.missing binding)
  have s6 := @record_slot env v BINDING_DESTRUCTURING Full.VariableCheck.destructuring _
    (by unfold BINDING_DESTRUCTURING; exact Full.VariableCheck.destructuring_index)
    (congrArg Full.VariableCheck.Binding.destructuring binding)
  have s7 := @record_slot env v BINDING_RESOURCE Full.VariableCheck.resourcePattern _
    (by unfold BINDING_RESOURCE; exact Full.VariableCheck.resource_pattern_index)
    (congrArg Full.VariableCheck.Binding.resource binding)
  have s8 := @record_slot env v DEFINITE_INITIALIZER Full.VariableCheck.definiteInitializer _
    (by unfold DEFINITE_INITIALIZER; exact Full.VariableCheck.definite_initializer_index)
    (congrArg Full.VariableCheck.Binding.initializer binding)
  have s9 := @record_slot env v DEFINITE_TYPE Full.VariableCheck.definiteType _
    (by unfold DEFINITE_TYPE; exact Full.VariableCheck.definite_type_index)
    (congrArg Full.VariableCheck.Binding.untyped binding)
  have s10 := @record_slot env v DEFINITE_CONTEXT Full.VariableCheck.definiteContext _
    (by unfold DEFINITE_CONTEXT; exact Full.VariableCheck.definite_context_index)
    (congrArg Full.VariableCheck.Binding.context binding)
  have s11 := @record_slot env v BINDING_LET Full.VariableCheck.named _
    (by unfold BINDING_LET; exact Full.VariableCheck.named_index)
    (congrArg Full.VariableCheck.Binding.named binding)
  intro best answer prior
  rw [«variables»]
  have combined := (
    s0.append (s1.append (s2.append (s3.append (s4.append (s5.append (s6.append (s7.append
      (s8.append (s9.append (s10.append s11))))))))))) prior
  rw [show VARIABLE_EMPTY.val = 312 by unfold VARIABLE_EMPTY; rfl,
    show VARIABLE_TRAILING.val = 313 by unfold VARIABLE_TRAILING; rfl,
    show RESOURCE_IN.val = 314 by unfold RESOURCE_IN; rfl,
    show RESOURCE_AMBIENT.val = 315 by unfold RESOURCE_AMBIENT; rfl,
    show RESOURCE_CASE.val = 316 by unfold RESOURCE_CASE; rfl,
    show BINDING_MISSING.val = 317 by unfold BINDING_MISSING; rfl,
    show BINDING_DESTRUCTURING.val = 318 by unfold BINDING_DESTRUCTURING; rfl,
    show BINDING_RESOURCE.val = 319 by unfold BINDING_RESOURCE; rfl,
    show DEFINITE_INITIALIZER.val = 320 by unfold DEFINITE_INITIALIZER; rfl,
    show DEFINITE_TYPE.val = 321 by unfold DEFINITE_TYPE; rfl,
    show DEFINITE_CONTEXT.val = 322 by unfold DEFINITE_CONTEXT; rfl,
    show BINDING_LET.val = 323 by unfold BINDING_LET; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
