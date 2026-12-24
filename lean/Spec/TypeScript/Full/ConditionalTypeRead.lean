import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ComputedNameRun
import Spec.TypeScript.Full.InferConstraintRun

namespace Spec.TypeScript.Full

open Initial

def conditionalExtendsReply (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  if ctx.flags.allowConditionalType then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.precedingLineBreak then .fail .miss
      else if t.kind = .kwExtends then
        if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit t t.span.stop { tokens := [t] }
      else .fail .miss
  else .fail .miss

def conditionalSeparatorReply (src : Read.Input) (ctx : Context) (pos : Nat) (k : TokenKind) :
    Reply Unit :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = k then .hit () t.span.stop { tokens := [t] }
    else if ctx.flags.typeProbe then .hit () pos {}
    else .fail (.syntaxError t.span.start)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_conditionalExtends :
    Doc.eval src.entry src.bytes call ctx pos conditionalExtends = conditionalExtendsReply src ctx pos := by
  cases allow : ctx.flags.allowConditionalType with
  | false => simp [conditionalExtendsReply, conditionalExtends, Doc.eval, allow]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [conditionalExtendsReply, conditionalExtends, Doc.eval, allow, hs]
    | ok t =>
      cases line : t.precedingLineBreak with
      | true => simp [conditionalExtendsReply, conditionalExtends, Doc.eval, allow, hs, line]
      | false =>
        by_cases hk : t.kind = .kwExtends
        · have ne : t.kind ≠ .eof := by rw [hk]; decide
          cases escaped : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
            simp only [conditionalExtendsReply, conditionalExtends, Doc.eval, typeKeyword, tok, allow,
              hs, line, Bool.not_false, Bool.false_eq_true, ite_eq_left (And.intro hk ne),
              ite_eq_left hk, escaped, ↓reduceIte] <;> rfl
        · simp [conditionalExtendsReply, conditionalExtends, Doc.eval, typeKeyword, tok, allow, hs, line, hk]

theorem eval_conditionalSeparator {k : TokenKind} (ne : k ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (conditionalSeparator k) = conditionalSeparatorReply src ctx pos k := by
  cases probe : ctx.flags.typeProbe with
  | false =>
    have plain : Doc.eval src.entry src.bytes call ctx pos (conditionalSeparator k) =
        Doc.eval (owner := .conditional_type) src.entry src.bytes call ctx pos (.map (fun _ => ()) (requiredRight k)) := by
      simp [conditionalSeparator, Doc.eval, probe]
    rw [plain, Doc.eval, eval_requiredRight (src := src) ne, conditionalSeparatorReply]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t => by_cases hk : t.kind = k <;> simp [hk, probe]
  | true =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [conditionalSeparator, conditionalSeparatorReply, Doc.eval, opt, tok, hs, probe]
    | ok t =>
      by_cases hk : t.kind = k <;>
        simp [conditionalSeparator, conditionalSeparatorReply, Doc.eval, opt, tok, hs, hk, ne, probe,
          Derivation.append]

end Spec.TypeScript.Full
