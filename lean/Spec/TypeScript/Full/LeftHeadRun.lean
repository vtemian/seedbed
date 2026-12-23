import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

open Initial

def leftImport (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwImport then markReply .left_hand_side "import_meta" pos (call .meta_property ctx pos)
    else .fail .miss

def leftInitial (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .left_hand_side "super" pos (call .super_expression ctx pos)) <|
  choiceReply (markReply .left_hand_side "import" pos (call .import_head ctx pos)) <|
  choiceReply (leftImport src call ctx pos) (markReply .left_hand_side "primary" pos
    (call .primary_expression ctx pos))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_leftImport :
    eval src call ctx pos (metaStart (r := .left_hand_side) ⟨"import_meta", by decide⟩ .kwImport) =
      leftImport src call ctx pos := by
  rw [metaStart, eval_tag, ite_eq_left (by rfl), nextKind, eval, eval, leftImport]
  cases hs : scan src pos .normal ctx.mode with
  | error e => simp [eval, hs, markReply]
  | ok t =>
    rw [peek_guard _ hs]
    by_cases h : t.kind = .kwImport
    · simp only [beq_iff_eq, ite_eq_left h, eval_ref]
      cases call .meta_property ctx pos <;> rfl
    · simp [h, markReply]

theorem eval_leftHead :
    eval src call ctx pos leftHead = leftInitial src call ctx pos := by
  rw [leftHead, eval_choice, eval_choice, eval_choice, eval_leftImport]
  simp only [eval_tag, eval_ref, leftInitial]
  rfl

end Spec.TypeScript.Full
