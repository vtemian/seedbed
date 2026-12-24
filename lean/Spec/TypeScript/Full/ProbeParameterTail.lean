import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArgumentsRun
import Spec.TypeScript.Full.ProbeParameterRest
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

def probeParameterFinish (src : Read.Input) (ctx : Context) (start : Nat) (items : Items Node) :
    Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .typeDelimiter with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .rightParen then enclosedFinish .parameters src ctx start items
    else .hit ⟨⟨start, items.span.stop⟩, items⟩ items.span.stop {}

def probeParameterTail (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (start : Nat) (items : Items Node) (fuel : Nat) : Reply Delimited :=
  bindReply (probeParameterRest src d extra ctx items fuel)
    (fun done _ => probeParameterFinish src ctx start done)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start d fuel : Nat}
  {extra : Rule → Bool} {items : Items Node}

theorem probeParameterFinish_committed : probeParameterFinish src ctx start items ≠ .fail .miss := by
  unfold probeParameterFinish
  split
  · simp
  split
  · exact enclosedFinish_committed
  · simp

theorem probeParameterFinish_settled (r : Rule) :
    probeParameterFinish src ctx start items ≠ .fail (.pending r) := by
  unfold probeParameterFinish
  split
  · simp
  split
  · exact enclosedFinish_settled r
  · simp

theorem probeParameterTail_committed :
    probeParameterTail src d extra ctx start items fuel ≠ .fail .miss := by
  unfold probeParameterTail
  cases h : probeParameterRest src d extra ctx items fuel with
  | fail why =>
    cases why <;> simp [bindReply]
    exact probeParameterRest_committed h
  | hit done stop tr =>
    cases hf : probeParameterFinish src ctx start done with
    | fail why =>
      cases why <;> simp [bindReply, hf]
      exact probeParameterFinish_committed hf
    | hit => simp [bindReply, hf]

theorem probeParameterTail_succ (valid : items.span.stop ≤ src.bytes.length) (fuel : Nat) :
    probeParameterTail src d extra ctx start items (fuel + 1) =
      match probeParameterRead src d extra ctx items.span.stop with
      | .fail .miss => probeParameterFinish src ctx start items
      | .fail why => .fail why
      | .hit part q first => prependReply first
          (probeParameterTail src d extra ctx start (pushProbeParameter items part q) fuel) := by
  rw [probeParameterTail, probeParameterRest_succ valid]
  cases probeParameterRead src d extra ctx items.span.stop with
  | fail why =>
    cases why
    case miss => exact bindReply_pure items items.span.stop (fun done _ =>
      probeParameterFinish src ctx start done)
    all_goals rfl
  | hit => exact bind_prepend ..

theorem eval_probeParameterFinish (probe : ctx.flags.typeProbe = true) (stop : items.span.stop = pos) :
    bindReply (cutReply pos (Doc.eval (owner := .parameter_list) src.entry src.bytes call ctx pos
      (typeClose .rightParen (requiredRight .rightParen))))
      (fun right q => .hit (⟨⟨start, right.span.stop⟩, items⟩ : Delimited) q {}) =
      probeParameterFinish src ctx start items := by
  subst pos
  unfold probeParameterFinish
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .typeDelimiter with
  | error =>
    rw [typeClose_probe_error .rightParen probe hs]
    rfl
  | ok t =>
    by_cases hk : t.kind = .rightParen
    · simp only [ite_eq_left hk, typeClose_match .rightParen hs hk]
      rw [eval_requiredRight (src := src) (kind := .rightParen) (by decide), enclosedFinish,
        CommaForm.closeGoal, CommaForm.closing]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .normal with
      | error => rfl
      | ok right =>
        by_cases hr : right.kind = .rightParen <;> simp only [hr, ↓reduceIte] <;> rfl
    · simp only [ite_eq_right hk, typeClose_missing .rightParen probe hs hk]
      rfl

end Spec.TypeScript.Full
