import Spec.TypeScript.Full.TypeAheadGroup
import Spec.TypeScript.Full.TypeFollowEval

namespace Spec.TypeScript.Full

open Initial

def typeAheadAt (src : Source) (ctx : Context) (t : Token) : Bool :=
  if t.kind = .leftParen then groupedLeadAt src ctx t.span.stop (src.length - t.span.stop + 1)
  else typeLeadAt src ctx false t

def constraintRoute (src : Source) (ctx : Context) (pos : Nat) : Except Diagnostic (Option Token) :=
  match scan src pos .normal ctx.mode with
  | .error e =>
    if (malformedToken src pos ctx.mode).any (· != .privateName) then .ok none else .error e
  | .ok t =>
    if typeAheadAt src ctx t then .ok none
    else if startsExpressionAt src ctx t then .ok (some t)
    else .ok none

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token} {r : Rule}

theorem typeStart_result (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (typeStart (r := r) (.peek .normal)) =
      if typeAheadAt src ctx t then .hit () pos {} else .fail .miss := by
  rw [typeStart, eval_choice, typeAheadAt]
  by_cases hp : t.kind = .leftParen
  · have hlead : typeArgumentLead ctx .leftParen = false := by
      simp [typeArgumentLead, show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
    rw [groupedTypeStart_result hs hp, ite_eq_left hp]
    cases groupedLeadAt src ctx t.span.stop (src.length - t.span.stop + 1) <;>
      simp [choiceReply, eval, signedTypeStart, tok, hs, hp, hlead, Failure.speculate]
  have hg : eval src call ctx pos (groupedTypeStart (r := r)) = .fail .miss := by
    simp [groupedTypeStart, eval, tok, hs, hp, Failure.speculate]
  rw [hg, ite_eq_right hp]
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src t.span.stop <;> cases hl : typeArgumentLead ctx .minus <;>
      simp [typeLeadAt, choiceReply, signedTypeStart, eval, tok, hs, hm, hn, hl] <;> rfl
  cases hl : typeArgumentLead ctx t.kind <;>
    simp [typeLeadAt, choiceReply, signedTypeStart, eval, tok, hs, hm, hl] <;> rfl

theorem typeAhead_result (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (typeAhead (r := r)) =
      if typeAheadAt src ctx t then .hit () pos {} else .fail .miss := by
  rw [typeAhead, eval_choice, eval_attempt, typeStart_result hs]
  cases typeAheadAt src ctx t <;>
    simp [attemptReply, Failure.speculate, choiceReply, eval, malformedToken_none hs]

theorem constraintRoute_some (select : constraintRoute src ctx pos = .ok (some t)) :
    scan src pos .normal ctx.mode = .ok t ∧ typeAheadAt src ctx t = false ∧
      startsExpressionAt src ctx t = true := by
  unfold constraintRoute at select
  split at select
  · split at select <;> contradiction
  next first hs =>
    split at select
    · contradiction
    next ht =>
      split at select
      next he => cases select; exact ⟨hs, by simpa using ht, he⟩
      · contradiction

end Spec.TypeScript.Full
