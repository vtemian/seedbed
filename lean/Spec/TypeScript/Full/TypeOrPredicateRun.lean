import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeOrPredicateEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_type_or_predicate (d : Nat) (on : extra .type_or_predicate = true) :
    run (incremental extra) src (d + 1) .type_or_predicate ctx pos =
      if namedPredicateStart src ctx pos then
        markReply .type_or_predicate "predicate" pos
          (cutReply pos (run (incremental extra) src d .type_predicate ctx pos))
      else markReply .type_or_predicate "type" pos (run (incremental extra) src d .type ctx pos) := by
  rw [run, incremental_step (body := typeOrPredicate) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeOrPredicate = _
  exact typeOrPredicate_result

end Spec.TypeScript.Full
