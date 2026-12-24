import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

open Initial

def leftImport (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwImport then markReply .left_hand_side "import_meta" pos (call .meta_property ctx pos)
    else .fail .miss

def leftInitial (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .left_hand_side "super" pos (call .super_expression ctx pos)) <|
  choiceReply (markReply .left_hand_side "import" pos (call .import_head ctx pos)) <|
  choiceReply (leftImport src call ctx pos) (markReply .left_hand_side "primary" pos
    (call .primary_expression ctx pos))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_leftImport :
    Doc.eval src.entry src.bytes call ctx pos (metaStart (r := .left_hand_side) ⟨"import_meta", by decide⟩ .kwImport) =
      leftImport src call ctx pos := by
  rw [metaStart, Doc.eval_tag, ite_eq_left (by rfl), nextKind, Doc.eval, Doc.eval, leftImport]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error e => simp [Doc.eval, hs, markReply]
  | ok t =>
    rw [Doc.peek_guard _ hs]
    by_cases h : t.kind = .kwImport
    · simp only [beq_iff_eq, ite_eq_left h, Doc.eval_ref]
      cases call .meta_property ctx pos <;> rfl
    · simp [h, markReply]

theorem eval_leftHead :
    Doc.eval src.entry src.bytes call ctx pos leftHead = leftInitial src call ctx pos := by
  rw [leftHead, Doc.eval_choice, Doc.eval_choice, Doc.eval_choice, eval_leftImport (src := src)]
  simp only [Doc.eval_tag, Doc.eval_ref, leftInitial]
  rfl

end Spec.TypeScript.Full
