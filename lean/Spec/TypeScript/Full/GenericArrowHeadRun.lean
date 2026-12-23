import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.ArrowDecisionRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def genericArrowHeadReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Delimited :=
  match arrowDecisionReply src ctx pos false true with
  | .fail why => .fail why
  | .hit .declined _ _ => .fail .miss
  | .hit _ _ _ => markReply .generic_arrow_head "parameters" pos (call .type_parameters ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem genericArrowHeadReply_accept {v : ArrowDecision} {q tr}
    (hit : arrowDecisionReply src ctx pos false true = .hit v q tr) (accept : v ≠ .declined) :
    genericArrowHeadReply src ctx pos call =
      markReply .generic_arrow_head "parameters" pos (call .type_parameters ctx pos) := by
  rw [genericArrowHeadReply, hit]
  cases v <;> first | rfl | contradiction

theorem eval_genericArrowHead :
    eval src call ctx pos genericArrowHead = genericArrowHeadReply src ctx pos call := by
  have hd : eval (owner := .generic_arrow_head) src call ctx pos genericArrowDecision =
      arrowDecisionReply src ctx pos false true := eval_genericArrowDecision
  rw [genericArrowHead, eval_tag, ite_eq_left (by rfl), eval, eval, eval, hd, genericArrowHeadReply]
  cases probe : arrowDecisionReply src ctx pos false true with
  | fail => rfl
  | hit v q tr =>
    rw [probe] at hd
    obtain ⟨hq, ht⟩ := (observe_hit_iff.mp hd).2
    subst q
    subst tr
    cases v with
    | declined => rfl
    | possible =>
      simp only [show (ArrowDecision.possible != .declined) = true by rfl, ↓reduceIte, eval_ref]
      cases call .type_parameters ctx pos <;> rfl
    | definite =>
      simp only [show (ArrowDecision.definite != .declined) = true by rfl, ↓reduceIte, eval_ref]
      cases call .type_parameters ctx pos <;> rfl

theorem run_incremental_generic_arrow_head (d : Nat) (on : extra .generic_arrow_head = true) :
    run (incremental extra) src (d + 1) .generic_arrow_head ctx pos =
      genericArrowHeadReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := genericArrowHead) on rfl]
  exact eval_genericArrowHead (call := run (incremental extra) src d)

end Spec.TypeScript.Full
