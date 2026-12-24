import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.Rules.Statement

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem block_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos block = .hit value stop tr) :
    ∃ left first items q right next inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok first ∧
      call .statement_list ctx left.span.stop = .hit items q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok next ∧ next.kind ≠ .equal ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .block
        (.many items (.flag first.precedingLineBreak .nil)) ∧
      value.children = items.values ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.block, "braces", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨⟨left, ⟨first, items⟩, right⟩, next⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, he, hv, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hn, valid⟩ := Doc.eval_validate_hit.mp hv
  obtain ⟨hs, rfl, rfl⟩ := Doc.peek_hit_iff.mp hn
  obtain ⟨_, q, _, _, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨ha, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨_, _, inner, hf, list, rfl⟩ := Doc.eval_seq_hit.mp hi
  obtain ⟨hb, rfl, rfl⟩ := Doc.peek_hit_iff.mp hf
  obtain ⟨hc, ht, rfl, rfl⟩ := requiredRight_hit hr
  refine ⟨left, first, items, q, right, next, inner, ha, hk, hb, list, hc, ht, rfl, hs, ?_, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩
  intro eq
  simp [eq] at valid

theorem block_equal_error {e : Enclosed (Token × Items Node)} {next : Token}
    (body : eval (owner := .block) src call ctx pos
      (.delimited (tok .leftBrace) (.seq (.peek .normal) (.ref .statement_list))
        (requiredRight .rightBrace)) = .hit e stop tr)
    (hs : scan src stop .normal ctx.mode = .ok next) (hk : next.kind = .equal) :
    eval src call ctx pos block = .fail (.syntaxError next.span.start) := by
  dsimp only [block]
  rw [eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval, body]
  simp [eval, hs, hk, markReply]

theorem moduleBlock_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos moduleBlock = .hit value stop tr) :
    ∃ left items q right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      call .statement_list ctx left.span.stop = .hit items q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .moduleBlock (.many items .nil) ∧
      value.children = items.values ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.module_block, "braces", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, q, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  exact ⟨e.left, e.value, q, e.right, inner, hs, hk, hi, ht, hu, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

end Spec.TypeScript.Full
