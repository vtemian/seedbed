import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ConditionalTypeRun
import Spec.TypeScript.Full.ConstructorTypeRun
import Spec.TypeScript.Full.FunctionTypeRun
import Spec.TypeScript.Full.ParameterListRun
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

theorem type_progress {src : Read.Input} {d pos stop : Nat} {ctx : Context} {v : Node}
    {extra : Rule → Bool} {tr : Derivation}
    (onType : extra .type = true) (onFunction : extra .function_type = true)
    (onParameters : extra .type_parameters = true)
    (hit : Read.run (incremental extra) src d .type ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  have le : pos ≤ src.bytes.length := by
    cases d with
    | zero => cases hit
    | succ d =>
      rw [run_incremental_type d onType] at hit
      cases d with
      | zero => cases hit
      | succ d =>
        rw [run_incremental_function_type d onFunction, functionTypeReply] at hit
        cases d with
        | zero => cases hit
        | succ d =>
          rw [run_incremental_type_parameters d onParameters, typeParameterListReply,
            enclosedReply] at hit
          cases hs : Doc.Reader.scan ⟨(ctx.enter .type).mode, src.entry⟩ src.bytes pos .normal with
          | error =>
            rw [hs] at hit
            cases ht : src.language.typed with
            | true => rw [ht] at hit; cases hit
            | false =>
              simp only [ht, Bool.false_eq_true, ↓reduceIte, functionAfterTypes, functionAfterLook,
                functionTypeIssue, hs, markReply, choiceReply] at hit
              cases on : extra .constructor_type with
              | false => rw [Read.incremental_pending rfl on] at hit; cases hit
              | true =>
                rw [run_incremental_constructor_type _ on, constructorTypeReply, hs] at hit
                cases hit
          | ok =>
            have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
            exact Nat.le_trans bounds.1 bounds.2
  exact Read.incremental_progress (r := .type) rfl le hit

end Spec.TypeScript.Full
