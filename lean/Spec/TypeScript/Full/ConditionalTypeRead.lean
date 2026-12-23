import Spec.TypeScript.Full.ComputedNameRun
import Spec.TypeScript.Full.InferConstraintRun

namespace Spec.TypeScript.Full

open Initial

def conditionalExtendsReply (src : Source) (ctx : Context) (pos : Nat) : Reply Token :=
  if ctx.flags.allowConditionalType then
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.precedingLineBreak then .fail .miss
      else if t.kind = .kwExtends then
        if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit t t.span.stop { tokens := [t] }
      else .fail .miss
  else .fail .miss

def conditionalSeparatorReply (src : Source) (ctx : Context) (pos : Nat) (k : TokenKind) :
    Reply Unit :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = k then .hit () t.span.stop { tokens := [t] }
    else if ctx.flags.typeProbe then .hit () pos {}
    else .fail (.syntaxError t.span.start)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_conditionalExtends :
    eval src call ctx pos conditionalExtends = conditionalExtendsReply src ctx pos := by
  cases allow : ctx.flags.allowConditionalType with
  | false => simp [conditionalExtendsReply, conditionalExtends, eval, allow]
  | true =>
    cases hs : scan src pos .normal ctx.mode with
    | error => simp [conditionalExtendsReply, conditionalExtends, eval, allow, hs]
    | ok t =>
      cases line : t.precedingLineBreak with
      | true => simp [conditionalExtendsReply, conditionalExtends, eval, allow, hs, line]
      | false =>
        by_cases hk : t.kind = .kwExtends
        · have ne : t.kind ≠ .eof := by rw [hk]; decide
          cases escaped : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
            simp only [conditionalExtendsReply, conditionalExtends, eval, typeKeyword, tok, allow,
              hs, line, Bool.not_false, Bool.false_eq_true, ite_eq_left (And.intro hk ne),
              ite_eq_left hk, escaped, ↓reduceIte] <;> rfl
        · simp [conditionalExtendsReply, conditionalExtends, eval, typeKeyword, tok, allow, hs, line, hk]

theorem eval_conditionalSeparator {k : TokenKind} (ne : k ≠ .eof) :
    eval src call ctx pos (conditionalSeparator k) = conditionalSeparatorReply src ctx pos k := by
  cases probe : ctx.flags.typeProbe with
  | false =>
    have plain : eval src call ctx pos (conditionalSeparator k) =
        eval (owner := .conditional_type) src call ctx pos (.map (fun _ => ()) (requiredRight k)) := by
      simp [conditionalSeparator, eval, probe]
    rw [plain, eval, eval_requiredRight ne, conditionalSeparatorReply]
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t => by_cases hk : t.kind = k <;> simp [hk, probe]
  | true =>
    cases hs : scan src pos .normal ctx.mode with
    | error => simp [conditionalSeparator, conditionalSeparatorReply, eval, opt, tok, hs, probe]
    | ok t =>
      by_cases hk : t.kind = k <;>
        simp [conditionalSeparator, conditionalSeparatorReply, eval, opt, tok, hs, hk, ne, probe,
          Derivation.append]

end Spec.TypeScript.Full
