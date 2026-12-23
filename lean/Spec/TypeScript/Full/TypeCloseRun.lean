import Spec.TypeScript.Full.ComputedNameRun
import Spec.TypeScript.Full.TypeGroupEval

namespace Spec.TypeScript.Full

open Initial

def typeCloseRequired (src : Source) (ctx : Context) (pos : Nat) (kind : TokenKind) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = kind then .hit t t.span.stop {tokens := [t]}
    else .fail (.syntaxError t.span.start)

def typeCloseReply (src : Source) (ctx : Context) (pos : Nat) (kind : TokenKind) : Reply Token :=
  if ctx.flags.typeProbe then
    match scan src pos .typeDelimiter ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = kind then typeCloseRequired src ctx pos kind
      else .hit ⟨kind, ⟨pos, pos⟩, [], .typeDelimiter, .plain⟩ pos {}
  else typeCloseRequired src ctx pos kind

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {kind : TokenKind}

theorem typeCloseReply_committed : typeCloseReply src ctx pos kind ≠ .fail .miss := by
  have required : typeCloseRequired src ctx pos kind ≠ .fail .miss := by
    unfold typeCloseRequired
    split
    · simp
    split <;> simp
  unfold typeCloseReply
  split
  · split
    · simp
    split
    · exact required
    · simp
  · exact required

theorem typeCloseReply_settled (owner : Rule) : typeCloseReply src ctx pos kind ≠ .fail (.pending owner) := by
  have required : typeCloseRequired src ctx pos kind ≠ .fail (.pending owner) := by
    unfold typeCloseRequired
    split
    · simp
    split <;> simp
  unfold typeCloseReply
  split
  · split
    · simp
    split
    · exact required
    · simp
  · exact required

theorem eval_typeCloseReply {r : Rule} (ne : kind ≠ .eof) :
    eval (owner := r) src call ctx pos (typeClose kind (requiredRight kind)) =
      typeCloseReply src ctx pos kind := by
  rw [typeCloseReply]
  cases probe : ctx.flags.typeProbe with
  | false =>
    rw [typeClose_strict probe, eval_requiredRight ne]
    rfl
  | true =>
    simp only [↓reduceIte]
    cases hs : scan src pos .typeDelimiter ctx.mode with
    | error e => exact typeClose_probe_error kind probe hs
    | ok t =>
      by_cases hk : t.kind = kind
      · rw [typeClose_match kind hs hk, eval_requiredRight ne]
        simp only [ite_eq_left hk, typeCloseRequired]
        rfl
      · simp only [ite_eq_right hk]
        exact typeClose_missing kind probe hs hk

end Spec.TypeScript.Full
