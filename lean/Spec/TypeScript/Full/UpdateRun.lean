import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.JsxAheadEval
import Spec.TypeScript.Full.JsxRootRun
import Spec.TypeScript.Full.UpdateOperandRun

namespace Spec.TypeScript.Full

open Initial

def updateJsxAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok next =>
    NameRole.property.accepts next.kind ||
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag with
      | .error _ => false
      | .ok right => right.kind == .greater

def updateReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match updateOp t.kind with
    | some op => updatePrefix ctx pos op t (call .left_hand_side ctx t.span.stop)
    | none =>
      if ctx.mode = .tsx ∧ t.kind = .less ∧ updateJsxAhead src ctx t.span.stop = true then
        jsxRootUpdate src ctx pos call
      else updateFinish src ctx pos (call .left_hand_side ctx pos)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {t : Token} {extra : Rule → Bool}

theorem updateJsxAhead_iff (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    (ctx.mode = .tsx ∧ t.kind = .less ∧ updateJsxAhead src ctx t.span.stop = true) ↔
      enabled .update_expression ⟨"jsx", by decide⟩ ctx = true ∧ jsxAheadTokens src ctx pos = true := by
  simp [enabled, Rule.alts, group, jsxAheadTokens, hs, updateJsxAhead]
  intro _ _
  rfl

private theorem eval_updateStart (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (.choice jsxUpdate updateOperand) =
      if ctx.mode = .tsx ∧ t.kind = .less ∧ updateJsxAhead src ctx t.span.stop = true then
        jsxRootUpdate src ctx pos (Read.run (incremental extra) src d)
      else updateFinish src ctx pos (Read.run (incremental extra) src d .left_hand_side ctx pos) := by
  have test := updateJsxAhead_iff hs
  rw [Doc.eval_choice, eval_updateOperand (src := src)]
  by_cases active : enabled .update_expression ⟨"jsx", by decide⟩ ctx = true
  · by_cases ahead : jsxAheadTokens src ctx pos = true
    · have good := test.mpr ⟨active, ahead⟩
      rw [ite_eq_left good, jsxRootUpdate_eval good.1 (by rw [jsxAhead_result, ite_eq_left ahead])]
      exact jsxRootUpdate_first _
    · rw [ite_eq_right (fun yes => ahead (test.mp yes).2), jsxUpdate, Doc.eval_tag, ite_eq_left active,
        Doc.eval, Doc.eval, Doc.eval, jsxAhead_result, ite_eq_right ahead]
      rfl
  · rw [ite_eq_right (fun yes => active (test.mp yes).1), jsxUpdate, Doc.eval_tag, ite_eq_right active]
    rfl

theorem eval_incremental_updateExpression :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos updateExpression =
      updateReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [updateExpression, Doc.eval_choice, Doc.eval_choice,
    eval_prefixUnary (src := src) (r := .update_expression) ⟨"pre_increment", by decide⟩ .increment
      (by decide) (.ref .left_hand_side) (by rfl),
    eval_prefixUnary (src := src) (r := .update_expression) ⟨"pre_decrement", by decide⟩ .decrement
      (by decide) (.ref .left_hand_side) (by rfl), updateReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [Doc.eval_ref, updateOp]
    by_cases inc : t.kind = .increment
    · simp only [ite_eq_left inc]
      exact prefixResult_choice _ _
    · simp only [ite_eq_right inc]
      by_cases dec : t.kind = .decrement
      · simp only [ite_eq_left dec]
        exact prefixResult_choice _ _
      · simp only [ite_eq_right dec]
        exact eval_updateStart (src := src) hs

theorem run_incremental_update_expression (d : Nat) (on : extra .update_expression = true) :
    Read.run (incremental extra) src (d + 1) .update_expression ctx pos =
      updateReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := updateExpression) on rfl (by decide), Read.eval]
  exact eval_incremental_updateExpression (src := src) (d := d)

end Spec.TypeScript.Full
