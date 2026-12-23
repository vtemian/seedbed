import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.AngleFailure
import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeProbeEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos d fuel : Nat} {t : Token}
  {extra : Rule → Bool} {r : Rule}

private def hole (ctx : Context) (pos : Nat) : Node :=
  Node.reference ctx (.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) none pos

private theorem eval_angleItem
    (blocked : ∀ p, call .type_argument ctx p = .fail (anglePending d)) :
    eval src call ctx pos (typeListItem (r := r)) =
      match angleRead src ctx d pos with
      | .error why => .fail why
      | .ok _ => .hit (hole ctx pos) pos {} := by
  rw [typeListItem, eval_choice, missingTypeArgument_result, eval_ref, blocked, angleRead]
  cases ctx.flags.typeProbe with
  | false => rfl
  | true =>
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok token =>
      by_cases hk : token.kind = .comma
      · simp only [ite_eq_left hk, ↓reduceIte] <;> rfl
      · simp only [ite_eq_right hk, ↓reduceIte] <;> rfl

private theorem eval_anglePair
    (blocked : ∀ p, call .type_argument ctx p = .fail (anglePending d))
    (first : angleRead src ctx d pos = .ok t) :
    eval src call ctx pos (.seq (tok .comma) (typeListItem (r := r))) =
      match angleRead src ctx d t.span.stop with
      | .error why => .fail why
      | .ok _ => .hit (t, hole ctx t.span.stop) t.span.stop {tokens := [t]} := by
  obtain ⟨_, hs, hk⟩ := angleRead_ok first
  have token : eval (owner := r) src call ctx pos (tok .comma) =
      .hit t t.span.stop {tokens := [t]} := by simp [tok, eval, hs, hk]
  rw [eval, token]
  dsimp only
  rw [eval_angleItem blocked]
  cases angleRead src ctx d t.span.stop <;> rfl

private theorem eval_angleGather
    (blocked : ∀ p, call .type_argument ctx p = .fail (anglePending d))
    (first : angleRead src ctx d pos = .ok t)
    (enough : src.length - pos < fuel) :
    gather (fun p => eval src call ctx p (.seq (tok .comma) (typeListItem (r := r)))) pos fuel =
      .fail (angleFailure src ctx d pos fuel) := by
  induction fuel generalizing pos t with
  | zero => rfl
  | succ fuel ih =>
    have step := (angleRead_progress first).1
    have remaining := angleRead_remaining first enough
    rw [gather, angleFailure, first]
    simp only [eval_anglePair blocked first]
    cases next : angleRead src ctx d t.span.stop with
    | error why =>
      have fail : angleFailure src ctx d t.span.stop fuel = why := by
        cases fuel with
        | zero => exact False.elim (Nat.not_lt_zero _ remaining)
        | succ n => rw [angleFailure, next]
      have ne := angleFailure_committed (ctx := ctx) (d := d) remaining
      rw [fail] at ne ⊢
      cases why <;> first | rfl | contradiction
    | ok token =>
      simp only [ite_eq_right (Nat.not_le_of_lt step), ih next remaining]

theorem eval_angleItems
    (blocked : ∀ p, call .type_argument ctx p = .fail (anglePending d)) :
    eval src call ctx pos (.commaItems (r := r) typeListItem true true) =
      .fail (angleFailure src ctx d pos (src.length - pos + 1)) := by
  have enough := Nat.lt_succ_self (src.length - pos)
  have ne := angleFailure_committed (ctx := ctx) (d := d) enough
  rw [eval_commaItems, Form.separated1, eval, eval, eval_angleItem blocked]
  cases first : angleRead src ctx d pos with
  | error why =>
    rw [angleFailure, first] at ne ⊢
    cases why <;> first | rfl | exact False.elim (ne rfl)
  | ok t =>
    dsimp only
    rw [eval, eval_many, eval_angleGather blocked first enough]
    cases h : angleFailure src ctx d pos (src.length - pos + 1) <;>
      first | rfl | exact False.elim (ne h)

private theorem eval_angleList (label : Alternative r) (right : Body r Token)
    (on : enabled r label ctx = true)
    (blocked : ∀ p, call .type_argument ctx p = .fail (anglePending d)) :
    eval src call ctx pos (.tag label (.map (fun e => Delimited.mk e.span e.value)
      (.delimited (.tok .typeDelimiter .less) (.commaItems typeListItem true true) right))) =
      .fail (angleEntry src ctx d pos) := by
  rw [eval_tag, ite_eq_left on, eval, Form.delimited, eval, eval, eval, angleEntry]
  cases scan src pos .typeDelimiter ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .less
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval_angleItems blocked]
      have ne := angleFailure_committed (ctx := ctx) (d := d)
        (Nat.lt_succ_self (src.length - left.span.stop))
      cases h : angleFailure src ctx d left.span.stop (src.length - left.span.stop + 1) <;>
        first | rfl | exact False.elim (ne h)
    · simp [hk, markReply]

theorem run_incremental_type_arguments (d : Nat) (on : extra .type_arguments = true)
    (off : extra .type_argument = false) :
    run (incremental extra) src (d + 1) .type_arguments ctx pos =
      .fail (angleEntry src ctx d pos) := by
  rw [run, incremental_step (body := typeArguments) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeArguments = _
  rw [typeArguments, eval_angleList (d := d)]
  · rfl
  · exact fun _ => anglePending_run off

theorem run_incremental_type_arguments_in_expression (d : Nat)
    (on : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    run (incremental extra) src (d + 1) .type_arguments_in_expression ctx pos =
      .fail (angleEntry src ctx d pos).speculate := by
  rw [run, incremental_step (body := typeArgumentsInExpression) on rfl]
  change eval src (run (incremental extra) src d) ctx pos typeArgumentsInExpression = _
  rw [typeArgumentsInExpression_result, expressionTypeList, eval_angleList (d := d)]
  · rfl
  · rfl
  · exact fun _ => anglePending_run off

end Spec.TypeScript.Full
