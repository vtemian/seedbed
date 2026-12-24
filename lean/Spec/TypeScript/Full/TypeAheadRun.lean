import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeAheadGroup
import Spec.TypeScript.Full.TypeFollowEval

namespace Spec.TypeScript.Full

open Initial

def typeAheadAt (src : Read.Input) (ctx : Context) (t : Token) : Bool :=
  if t.kind = .leftParen then groupedLeadAt src ctx t.span.stop (src.bytes.length - t.span.stop + 1)
  else typeLeadAt src ctx false t

def constraintRoute (src : Read.Input) (ctx : Context) (pos : Nat) : Except Diagnostic (Option Token) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e =>
    if (malformedToken src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) ctx.mode).any
        (· != .privateName) then .ok none else .error e
  | .ok t =>
    if typeAheadAt src ctx t then .ok none
    else if startsExpressionAt src ctx t then .ok (some t)
    else .ok none

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token} {r : Rule}

theorem typeStart_result (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (typeStart (r := r) (.peek .normal)) =
      if typeAheadAt src ctx t then .hit () pos {} else .fail .miss := by
  rw [typeStart, Doc.eval_choice, typeAheadAt]
  by_cases hp : t.kind = .leftParen
  · have hlead : typeArgumentLead ctx .leftParen = false := by
      simp [typeArgumentLead, show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
    rw [groupedTypeStart_result (src := src) hs hp, ite_eq_left hp]
    cases groupedLeadAt src ctx t.span.stop (src.bytes.length - t.span.stop + 1) <;>
      simp [choiceReply, Doc.eval, signedTypeStart, tok, hs, hp, hlead, Failure.speculate]
  have hg : Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := r)) = .fail .miss := by
    simp [groupedTypeStart, Doc.eval, tok, hs, hp, Failure.speculate]
  rw [hg, ite_eq_right hp]
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop) <;>
      cases hl : typeArgumentLead ctx .minus <;>
        simp [typeLeadAt, choiceReply, signedTypeStart, Doc.eval, tok, hs, hm, hn, hl] <;> rfl
  cases hl : typeArgumentLead ctx t.kind <;>
    simp [typeLeadAt, choiceReply, signedTypeStart, Doc.eval, tok, hs, hm, hl] <;> rfl

theorem typeAhead_result (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (typeAhead (r := r)) =
      if typeAheadAt src ctx t then .hit () pos {} else .fail .miss := by
  rw [typeAhead, Doc.eval_choice, Doc.eval_attempt, typeStart_result (src := src) hs]
  cases typeAheadAt src ctx t <;>
    simp [attemptReply, Failure.speculate, choiceReply, Doc.eval, malformedToken_none (src := src) hs]

theorem constraintRoute_some (select : constraintRoute src ctx pos = .ok (some t)) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ typeAheadAt src ctx t = false ∧
      startsExpressionAt src ctx t = true := by
  unfold constraintRoute at select
  split at select
  · split at select <;> cases select
  next first hs =>
    split at select
    · cases select
    next ht =>
      split at select
      next he => cases select; exact ⟨hs, by simpa using ht, he⟩
      · cases select

end Spec.TypeScript.Full
