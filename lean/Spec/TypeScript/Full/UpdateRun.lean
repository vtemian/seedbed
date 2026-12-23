import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.JsxAheadEval
import Spec.TypeScript.Full.JsxDispatchEval
import Spec.TypeScript.Full.UpdateOperandRun

namespace Spec.TypeScript.Full

open Initial

def updateJsxAhead (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok next =>
    NameRole.property.accepts next.kind ||
      match scan src pos .jsxTag ctx.mode with
      | .error _ => false
      | .ok right => right.kind == .greater

def updateReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match updateOp t.kind with
    | some op => updatePrefix ctx pos op t (call .left_hand_side ctx t.span.stop)
    | none =>
      if ctx.mode = .tsx ∧ t.kind = .less ∧ updateJsxAhead src ctx t.span.stop = true then
        call .jsx_fragment (ctx.enter (.jsx .expression)) pos
      else updateFinish src ctx pos (call .left_hand_side ctx pos)

def jsxPending (d : Nat) : Failure :=
  if d = 0 then .exhausted else .pending .jsx_fragment

variable {src : Source} {ctx : Context} {pos d : Nat} {t : Token} {extra : Rule → Bool}

theorem jsxPending_run (off : extra .jsx_fragment = false) :
    run (incremental extra) src d .jsx_fragment ctx pos = .fail (jsxPending d) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem updateJsxAhead_iff (hs : scan src pos .normal ctx.mode = .ok t) :
    (ctx.mode = .tsx ∧ t.kind = .less ∧ updateJsxAhead src ctx t.span.stop = true) ↔
      enabled .update_expression ⟨"jsx", by decide⟩ ctx = true ∧ jsxAheadTokens src ctx pos = true := by
  simp [enabled, Rule.alts, group, jsxAheadTokens, hs, updateJsxAhead]
  intro _ _
  rfl

private theorem eval_updateStart (hs : scan src pos .normal ctx.mode = .ok t)
    (off : extra .jsx_fragment = false) :
    eval src (run (incremental extra) src d) ctx pos (.choice jsxUpdate updateOperand) =
      if ctx.mode = .tsx ∧ t.kind = .less ∧ updateJsxAhead src ctx t.span.stop = true then
        run (incremental extra) src d .jsx_fragment (ctx.enter (.jsx .expression)) pos
      else updateFinish src ctx pos (run (incremental extra) src d .left_hand_side ctx pos) := by
  have test := updateJsxAhead_iff hs
  rw [eval_choice, eval_updateOperand, jsxUpdate, eval_tag]
  by_cases active : enabled .update_expression ⟨"jsx", by decide⟩ ctx = true
  · rw [ite_eq_left active, eval, eval, eval, jsxAhead_result]
    by_cases ahead : jsxAheadTokens src ctx pos = true
    · simp only [ite_eq_left ahead, ite_eq_left (test.mpr ⟨active, ahead⟩)]
      rw [eval, eval_cut, jsxRoot_result, jsxPending_run off]
      cases d <;> rfl
    · rw [ite_eq_right ahead, ite_eq_right (fun yes => ahead (test.mp yes).2)]
      rfl
  · rw [ite_eq_right active, ite_eq_right (fun yes => active (test.mp yes).1)]
    rfl

theorem eval_incremental_updateExpression (off : extra .jsx_fragment = false) :
    eval src (run (incremental extra) src d) ctx pos updateExpression =
      updateReply src ctx pos (run (incremental extra) src d) := by
  rw [updateExpression, eval_choice, eval_choice,
    eval_prefixUnary (r := .update_expression) ⟨"pre_increment", by decide⟩ .increment
      (by decide) (.ref .left_hand_side) (by rfl),
    eval_prefixUnary (r := .update_expression) ⟨"pre_decrement", by decide⟩ .decrement
      (by decide) (.ref .left_hand_side) (by rfl), updateReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [eval_ref, updateOp]
    by_cases inc : t.kind = .increment
    · simp only [ite_eq_left inc]
      exact prefixResult_choice _ _
    · simp only [ite_eq_right inc]
      by_cases dec : t.kind = .decrement
      · simp only [ite_eq_left dec]
        exact prefixResult_choice _ _
      · simp only [ite_eq_right dec]
        exact eval_updateStart hs off

theorem run_incremental_update_expression (d : Nat) (on : extra .update_expression = true)
    (off : extra .jsx_fragment = false) :
    run (incremental extra) src (d + 1) .update_expression ctx pos =
      updateReply src ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := updateExpression) on rfl]
  exact eval_incremental_updateExpression (d := d) off

end Spec.TypeScript.Full
