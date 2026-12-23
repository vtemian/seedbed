import Spec.TypeScript.Full.ConditionalTypeRun
import Spec.TypeScript.Full.FunctionTypeRun
import Spec.TypeScript.Full.ParameterListRun
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

theorem type_progress {src : Source} {d pos stop : Nat} {ctx : Context} {v : Node}
    {extra : Rule → Bool} {tr : Derivation}
    (onType : extra .type = true) (onFunction : extra .function_type = true)
    (onParameters : extra .type_parameters = true)
    (hit : run (incremental extra) src d .type ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have le : pos ≤ src.length := by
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
          cases hs : scan src pos .normal (ctx.enter .type).mode with
          | error => rw [hs] at hit; cases hit
          | ok =>
            have bounds := (scan_valid hs).1.1.bounds
            exact Nat.le_trans bounds.1 bounds.2
  exact incremental_progress (r := .type) rfl le hit

end Spec.TypeScript.Full
