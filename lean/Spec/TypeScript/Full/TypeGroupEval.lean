import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

theorem typeParenClose_strict {src : Read.Input} (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos typeParenClose =
      Doc.eval src.entry src.bytes call ctx pos (requiredRight (r := .parenthesized_type) .rightParen) :=
  typeClose_strict strict

theorem typeParenClose_missing {src : Read.Input} {t : Token} (probe : ctx.flags.typeProbe = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter = .ok t) (hk : t.kind ≠ .rightParen) :
    Doc.eval src.entry src.bytes call ctx pos typeParenClose =
      .hit ⟨.rightParen, ⟨pos, pos⟩, [], .typeDelimiter, .plain⟩ pos {} :=
  typeClose_missing .rightParen probe hs hk

theorem parenthesizedType_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos parenthesizedType = .hit value stop tr ↔
      ∃ left child q inner right,
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftParen ∧
        call .type ctx left.span.stop = .hit child q inner ∧
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightParen ∧
        stop = right.span.stop ∧
        value = Node.inContext ctx ⟨left.span.start, stop⟩ .parenthesizedType (.child child .nil) ∧
        tr = ⟨left :: (inner.tokens ++ [right]),
          ⟨.parenthesized_type, "group", pos, stop⟩ :: inner.marks⟩ := by
  rw [parenthesizedType, Doc.eval_tag_hit, and_iff_right (by rfl)]
  simp only [Doc.eval_mapWithContext_hit, Doc.eval_delimited_hit, typeParenClose_strict strict]
  constructor
  · rintro ⟨_, ⟨e, ⟨_, q, _, inner, _, hl, hc, hr, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
    obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
    exact ⟨e.left, e.value, q, inner, e.right, hs, hk, hc, ht, hu, rfl, rfl,
      by simp [Derivation.append]⟩
  · rintro ⟨left, child, q, inner, right, hs, hk, hc, ht, hu, rfl, rfl, rfl⟩
    let first : Derivation := { tokens := [left] }
    let last : Derivation := { tokens := [right] }
    refine ⟨first.append (inner.append last), ⟨⟨left, child, right⟩,
      ⟨left.span.stop, q, first, inner, last, ?_, hc, ?_, rfl⟩, rfl⟩, ?_⟩
    · simp [tok, Doc.eval, hs, hk, first]
    · simp [requiredRight, tok, Doc.eval, ht, hu, last, Derivation.append]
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

theorem typeRule_result {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos typeRule =
      choiceReply (markReply .type "function" pos (call .function_type (ctx.enter .type) pos))
        (choiceReply (markReply .type "constructor" pos (call .constructor_type (ctx.enter .type) pos))
          (markReply .type "conditional" pos (call .conditional_type (ctx.enter .type) pos))) := by
  rw [typeRule, Doc.eval_within, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]

end Spec.TypeScript.Full
