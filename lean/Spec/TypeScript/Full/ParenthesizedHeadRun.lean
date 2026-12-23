import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem run_incremental_parenthesized_head (d : Nat)
    (on : extra .parenthesized_head = true) :
    run (incremental extra) src (d + 1) .parenthesized_head ctx pos =
      markReply .parenthesized_head "parameters" pos
        (run (incremental extra) src d .parameter_list ctx pos) := by
  rw [run, incremental_step (body := parenthesizedHead) on rfl]
  change eval src (run (incremental extra) src d) ctx pos parenthesizedHead = _
  rw [parenthesizedHead, eval_tag, ite_eq_left (by rfl), eval_ref]

end Spec.TypeScript.Full
