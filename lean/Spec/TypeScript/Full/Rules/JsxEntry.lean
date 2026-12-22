import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Body

namespace Spec.TypeScript.Full

open Initial

def jsxStartAt {r} (goal : Goal) (kind : TokenKind) : Body r Token :=
  .map Prod.snd (.seq (.guard (fun ctx _ => ctx.flags.jsxEntry.goal == goal) .context)
    (.tok goal kind))

def jsxStart {r} (kind : TokenKind) : Body r Token :=
  .choice (jsxStartAt .jsxChild kind)
    (.choice (jsxStartAt .jsxAttribute kind) (jsxStartAt .normal kind))

variable {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_jsxStartAt (goal : Goal) (kind : TokenKind) :
    eval (owner := r) src call ctx pos (jsxStartAt goal kind) =
      if ctx.flags.jsxEntry.goal == goal then eval (owner := r) src call ctx pos (.tok goal kind)
      else .fail .miss := by
  rw [jsxStartAt, eval_map, eval_seq, eval, eval]
  cases h : ctx.flags.jsxEntry.goal == goal
  · simp [h, bindReply]
  · simp only [h, ↓reduceIte, bindReply_pure]
    cases eval (owner := r) src call ctx pos (.tok goal kind) <;>
      simp [bindReply, Derivation.append]

private theorem choice_miss (x : Reply Token) : choiceReply x (.fail .miss) = x := by
  cases x with
  | hit => rfl
  | fail f => cases f <;> rfl

theorem eval_jsxStart (kind : TokenKind) :
    eval (owner := r) src call ctx pos (jsxStart kind) =
      eval (owner := r) src call ctx pos (.tok ctx.flags.jsxEntry.goal kind) := by
  rw [jsxStart, eval_choice, eval_choice, eval_jsxStartAt, eval_jsxStartAt, eval_jsxStartAt]
  cases h : ctx.flags.jsxEntry <;> simp [JsxEntry.goal, choice_miss] <;> rfl

end Spec.TypeScript.Full
