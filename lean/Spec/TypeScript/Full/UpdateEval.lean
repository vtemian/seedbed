import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {tr : Derivation}

theorem postfixToken_hit {r : Rule} {kind : TokenKind} :
    Doc.eval src.entry src.bytes call ctx pos (postfixToken (r := r) kind) = .hit t stop tr ↔
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧ t.kind ≠ .eof ∧
      t.precedingLineBreak = false ∧ stop = t.span.stop ∧ tr = { tokens := [t] } := by
  rw [postfixToken, Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp
  | ok u =>
    by_cases h : u.kind = kind ∧ u.kind ≠ .eof <;> simp [h] <;> grind

theorem postfixToken_lineBreak {r : Rule} (kind : TokenKind) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos (postfixToken (r := r) kind) = .fail .miss := by
  rw [postfixToken, Doc.eval, tok, Doc.eval, hs]
  by_cases h : t.kind = kind ∧ t.kind ≠ .eof
  · simp only [ite_eq_left h, hb]
    rfl
  · simp [h]

theorem nonNullSuffix_hit {r : Rule} {action : Access} (label : Alternative r)
    (active : enabled r label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (nonNullSuffix label) = .hit action stop tr ↔
      ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .bang ∧
        t.precedingLineBreak = false ∧ action = .nonNull ∧ stop = t.span.stop ∧
        tr = ⟨[t], [⟨r, label.val, pos, stop⟩]⟩ := by
  rw [nonNullSuffix, Doc.eval_tag_hit, and_iff_right active]
  simp only [Doc.eval_map_hit, postfixToken_hit]
  constructor
  · rintro ⟨_, ⟨t, ⟨hs, hk, _, hb, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨t, hs, hk, hb, rfl, rfl, rfl⟩
  · rintro ⟨t, hs, hk, hb, rfl, rfl, rfl⟩
    exact ⟨{ tokens := [t] }, ⟨t, ⟨hs, hk, by simp [hk], hb, rfl, rfl⟩, rfl⟩, rfl⟩

theorem nonNullSuffix_lineBreak {r : Rule} (label : Alternative r)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind = .bang)
    (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos (nonNullSuffix label) = .fail .miss ∧
      Doc.eval src.entry src.bytes call ctx pos (tok (r := .unary_expression) .bang) =
        .hit t t.span.stop { tokens := [t] } := by
  constructor
  · rw [nonNullSuffix, Doc.eval_tag, Doc.eval_map, postfixToken_lineBreak _ hs hb]
    split <;> rfl
  · simp [tok, Doc.eval, hs, hk]

theorem updateTail_lineBreak (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos updateTail = .fail .miss := by
  simp only [updateTail, Doc.eval_choice, postfixUpdate, Doc.eval_tag, Doc.eval_mapWithContext,
    postfixToken_lineBreak _ hs hb]
  rfl

theorem updateOperand_lineBreak {operand : Node}
    (hit : call .left_hand_side ctx pos = .hit operand stop tr)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t) (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos updateOperand =
      .hit operand stop { tr with marks := ⟨.update_expression, "operand", pos, stop⟩ :: tr.marks } := by
  rw [updateOperand, Doc.eval, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, hit]
  simp [markReply, Doc.eval_opt, updateTail_lineBreak hs hb, optReply, Derivation.append]

end Spec.TypeScript.Full
