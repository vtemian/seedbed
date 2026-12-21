import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {tr : Derivation}

theorem postfixToken_hit {kind : TokenKind} :
    eval src call ctx pos (postfixToken kind) = .hit t stop tr ↔
      scan src pos .normal ctx.mode = .ok t ∧ t.kind = kind ∧ t.kind ≠ .eof ∧
      t.precedingLineBreak = false ∧ stop = t.span.stop ∧ tr = { tokens := [t] } := by
  rw [postfixToken, eval, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => simp
  | ok u =>
    by_cases h : u.kind = kind ∧ u.kind ≠ .eof <;> simp [h] <;> grind

theorem postfixToken_lineBreak (kind : TokenKind) (hs : scan src pos .normal ctx.mode = .ok t)
    (hb : t.precedingLineBreak = true) :
    eval src call ctx pos (postfixToken kind) = .fail .miss := by
  rw [postfixToken, eval, tok, eval, hs]
  by_cases h : t.kind = kind ∧ t.kind ≠ .eof
  · simp only [ite_eq_left h, hb]
    rfl
  · simp [h]

theorem updateTail_lineBreak (hs : scan src pos .normal ctx.mode = .ok t)
    (hb : t.precedingLineBreak = true) :
    eval src call ctx pos updateTail = .fail .miss := by
  simp only [updateTail, eval_choice, postfixUpdate, eval_tag, eval_mapWithContext,
    postfixToken_lineBreak _ hs hb]
  rfl

theorem updateOperand_lineBreak {operand : Node}
    (hit : call .left_hand_side ctx pos = .hit operand stop tr)
    (hs : scan src stop .normal ctx.mode = .ok t) (hb : t.precedingLineBreak = true) :
    eval src call ctx pos updateOperand =
      .hit operand stop { tr with marks := ⟨.update_expression, "operand", pos, stop⟩ :: tr.marks } := by
  rw [updateOperand, eval, eval, eval_tag, ite_eq_left (by rfl), eval_ref, hit]
  simp [markReply, eval_opt, updateTail_lineBreak hs hb, optReply, Derivation.append]

end Spec.TypeScript.Full
