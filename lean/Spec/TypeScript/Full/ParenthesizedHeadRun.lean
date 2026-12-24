import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_parenthesized_head (d : Nat)
    (on : extra .parenthesized_head = true) :
    Read.run (incremental extra) src (d + 1) .parenthesized_head ctx pos =
      markReply .parenthesized_head "parameters" pos
        (Read.run (incremental extra) src d .parameter_list ctx pos) := by
  rw [Read.incremental_step (body := parenthesizedHead) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos parenthesizedHead = _
  rw [parenthesizedHead, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]

end Spec.TypeScript.Full
