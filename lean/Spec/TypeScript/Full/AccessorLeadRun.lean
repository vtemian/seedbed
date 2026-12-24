import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.MemberLook
import Spec.TypeScript.Full.ImportTokenRun

namespace Spec.TypeScript.Full

open Initial

def accessorWord (getter : Bool) : TokenKind :=
  if getter then .kwGet else .kwSet

def accessorNameAhead (t : Token) : Bool :=
  t.kind == .leftBracket || memberLiteral t

def accessorHead (src : Read.Input) (ctx : Context) (kw : Token) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
  | .error _ => .fail .miss
  | .ok name =>
    if accessorNameAhead name then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else .hit kw kw.span.stop {tokens := [kw]}
    else .fail .miss

def accessorLeadReply (src : Read.Input) (ctx : Context) (pos : Nat) (getter : Bool) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => .fail .miss
  | .ok kw => if kw.kind = accessorWord getter then accessorHead src ctx kw else .fail .miss

variable {src : Read.Input} {call : Call Value} {r : Rule} {ctx : Context} {pos : Nat}

private theorem accessor_name :
    Doc.eval src.entry src.bytes call ctx pos (.choice (tok .leftBracket) (literalPropertyToken (r := r))) =
      tokenChoice accessorNameAhead src ctx pos := by
  rw [Doc.eval_choice, eval_importToken (src := src) (by decide), eval_literalPropertyToken (src := src), importToken,
    tokenChoice, tokenChoice]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBracket <;>
      simp [h, accessorNameAhead, choiceReply]

theorem eval_accessorLead (getter : Bool) :
    Doc.eval src.entry src.bytes call ctx pos (accessorLead (r := r) getter) = accessorLeadReply src ctx pos getter := by
  let k := accessorWord getter
  have ne : k ≠ .eof := by dsimp only [k, accessorWord]; cases getter <;> decide
  change Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq
    (.look (.seq (tok k) (.choice (tok .leftBracket) (literalPropertyToken (r := r)))))
    (typeKeyword k))) = _
  rw [Doc.eval, Doc.eval, Doc.eval, Doc.eval, eval_importToken (src := src) ne, importToken, accessorLeadReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases key : kw.kind = accessorWord getter
    case neg => simp [k, key, Failure.speculate]
    have eq : kw.kind = k := key
    simp only [ite_eq_left key, ite_eq_left eq, accessor_name, tokenChoice, accessorHead]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => rfl
    | ok name =>
      simp only
      cases accessorNameAhead name with
      | false => rfl
      | true =>
        simp only [↓reduceIte, eval_importWord (src := src) ne, importWord, hs, ite_eq_left eq]
        cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) <;> rfl

end Spec.TypeScript.Full
