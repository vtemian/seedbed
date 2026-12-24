import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.TypeOrPredicateEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_type_or_predicate (d : Nat) (on : extra .type_or_predicate = true) :
    Read.run (incremental extra) src (d + 1) .type_or_predicate ctx pos =
      if namedPredicateStart src ctx pos then
        markReply .type_or_predicate "predicate" pos
          (cutReply pos (Read.run (incremental extra) src d .type_predicate ctx pos))
      else markReply .type_or_predicate "type" pos (Read.run (incremental extra) src d .type ctx pos) := by
  rw [Read.incremental_step (body := typeOrPredicate) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeOrPredicate = _
  exact typeOrPredicate_result

end Spec.TypeScript.Full
