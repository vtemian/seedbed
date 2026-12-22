import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

theorem typeParenClose_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos typeParenClose =
      eval src call ctx pos (requiredRight (r := .parenthesized_type) .rightParen) := by
  simp [typeParenClose, typeClose, eval, strict]

theorem typeClose_missing {r : Rule} {t : Token} {outer : TokenKind} (kind : TokenKind)
    (probe : ctx.flags.typeProbe = true)
    (hs : scan src pos .typeDelimiter ctx.mode = .ok t)
    (hk : t.kind = .greater ∨ t.kind = .comma ∨ t.kind = outer) :
    eval src call ctx pos (typeClose (r := r) kind outer) =
      .hit ⟨kind, ⟨pos, pos⟩, [], .normal, .plain⟩ pos {} := by
  simp [typeClose, eval, probe, hs, or_assoc, hk]
  rfl

theorem typeParenClose_missing {t : Token} (probe : ctx.flags.typeProbe = true)
    (hs : scan src pos .typeDelimiter ctx.mode = .ok t)
    (hk : t.kind = .greater ∨ t.kind = .comma ∨ t.kind = .rightBracket) :
    eval src call ctx pos typeParenClose =
      .hit ⟨.rightParen, ⟨pos, pos⟩, [], .normal, .plain⟩ pos {} :=
  typeClose_missing .rightParen probe hs hk

theorem parenthesizedType_hit (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos parenthesizedType = .hit value stop tr ↔
      ∃ left child q inner right,
        scan src pos .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
        call .type ctx left.span.stop = .hit child q inner ∧
        scan src q .normal ctx.mode = .ok right ∧ right.kind = .rightParen ∧
        stop = right.span.stop ∧
        value = Node.inContext ctx ⟨left.span.start, stop⟩ .parenthesizedType (.child child .nil) ∧
        tr = ⟨left :: (inner.tokens ++ [right]),
          ⟨.parenthesized_type, "group", pos, stop⟩ :: inner.marks⟩ := by
  rw [parenthesizedType, eval_tag_hit, and_iff_right (by rfl)]
  simp only [eval_mapWithContext_hit, eval_delimited_hit, typeParenClose_strict strict]
  constructor
  · rintro ⟨_, ⟨e, ⟨_, q, _, inner, _, hl, hc, hr, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit hl
    obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
    exact ⟨e.left, e.value, q, inner, e.right, hs, hk, hc, ht, hu, rfl, rfl,
      by simp [Derivation.append]⟩
  · rintro ⟨left, child, q, inner, right, hs, hk, hc, ht, hu, rfl, rfl, rfl⟩
    let first : Derivation := { tokens := [left] }
    let last : Derivation := { tokens := [right] }
    refine ⟨first.append (inner.append last), ⟨⟨left, child, right⟩,
      ⟨left.span.stop, q, first, inner, last, ?_, hc, ?_, rfl⟩, rfl⟩, ?_⟩
    · simp [tok, eval, hs, hk, first]
    · simp [requiredRight, tok, eval, ht, hu, last, Derivation.append]
    · simp [first, last, Derivation.append]

theorem thisType_result :
    eval src call ctx pos thisType =
      match scan src pos .normal ctx.mode with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if t.kind ≠ .kwThis then .fail .miss
        else if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit (Node.inContext ctx t.span .thisType .nil) t.span.stop
          ⟨[t], [⟨.this_type, "this", pos, t.span.stop⟩]⟩ := by
  rw [thisType, typeKeywordLeaf, eval_tag, ite_eq_left (by rfl), eval_mapWithContext]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, tok, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .kwThis
    · by_cases escaped : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
        simp [eval, tok, hs, hk, escaped, markReply]
    · simp [eval, tok, hs, hk, markReply]

theorem typeRule_result :
    eval src call ctx pos typeRule =
      markReply .type "conditional" pos (call .conditional_type (ctx.enter .type) pos) := by
  rw [typeRule, eval_within, eval_tag, ite_eq_left (by rfl), eval_ref]

end Spec.TypeScript.Full
