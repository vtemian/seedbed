import Spec.TypeScript.Full.Rules.JsxEntry
import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Full.Read

open Initial

variable {r : Rule} {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_jsxStartAt (goal : Goal) (kind : TokenKind) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (jsxStartAt goal kind) =
      if ctx.flags.jsxEntry.goal == goal then Doc.eval (owner := r) src.entry src.bytes call ctx pos (.tok goal kind)
      else .fail .miss := by
  simp only [jsxStartAt, Doc.eval]
  by_cases hg : (ctx.flags.jsxEntry.goal == goal) = true
  · simp only [hg, ↓reduceIte]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
    | error => rfl
    | ok t =>
      by_cases h : t.kind = kind ∧ t.kind ≠ .eof
      · simp only [ite_eq_left h]
        rfl
      · simp only [ite_eq_right h]
  · rw [ite_eq_right hg, ite_eq_right hg]

private theorem choice_miss (x : Reply Token) : choiceReply x (.fail .miss) = x := by
  cases x with
  | hit => rfl
  | fail f => cases f <;> rfl

theorem eval_jsxStart (kind : TokenKind) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (jsxStart kind) =
      Doc.eval (owner := r) src.entry src.bytes call ctx pos (.tok ctx.flags.jsxEntry.goal kind) := by
  rw [jsxStart, Doc.eval_choice, Doc.eval_choice, Read.eval_jsxStartAt (src := src),
    Read.eval_jsxStartAt (src := src), Read.eval_jsxStartAt (src := src)]
  cases h : ctx.flags.jsxEntry <;> simp [JsxEntry.goal, choice_miss] <;> rfl

end Spec.TypeScript.Full.Read
