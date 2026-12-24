import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Fold
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem jsxSpreadOperand_hit {src : Read.Input} {r : Rule} :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos jsxSpreadOperand = .hit value stop tr ↔
      call .expression (ctx.enter (.jsx .expression)) pos = .hit value stop tr := by
  rw [jsxSpreadOperand, Doc.eval_within, Doc.eval_choice, Doc.eval_ref]
  cases call .expression (ctx.enter (.jsx .expression)) pos with
  | hit => rfl
  | fail why => cases why <;> simp [choiceReply, missingExpression, Doc.eval_validate_hit]

theorem jsxSpreadAttribute_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxSpreadAttribute = .hit value stop tr) :
    value.kind = .jsxSpreadAttribute ∧ ∃ left dots right expr q inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok dots ∧ dots.kind = .ellipsis ∧
      call .expression (ctx.enter (.jsx .expression)) dots.span.stop = .hit expr q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧ stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .jsxSpreadAttribute (.child expr .nil) := by
  obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨left, ⟨dots, expr⟩, right⟩, he, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, q, _, _, _, hl, hi, hr, _⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨ha, hk, rfl, _⟩ := Read.normalToken_hit hl
  obtain ⟨_, _, inner, hd, hx, _⟩ := (Doc.eval_seq_hit (x := dots) (y := expr)).mp hi
  obtain ⟨hb, ht, rfl, _⟩ := requiredRight_hit hd
  obtain ⟨hc, hu, rfl, _⟩ := requiredRight_hit hr
  exact ⟨rfl, left, dots, right, expr, q, inner, ha, hk, hb, ht, jsxSpreadOperand_hit.mp hx,
    hc, hu, rfl, rfl⟩

theorem jsxSpreadChild_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxSpreadChild = .hit value stop tr) :
    value.kind = .jsxExpression ∧ ∃ left dots right expr q inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild = .ok left ∧ left.kind = .leftBrace ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes left.span.stop .normal = .ok dots ∧ dots.kind = .ellipsis ∧
      call .expression (ctx.enter (.jsx .expression)) dots.span.stop = .hit expr q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧ stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .jsxExpression
        (.optional (some (Node.inContext ctx dots.span .dotDotDotToken .nil))
          (.optional (some expr) .nil)) := by
  obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨left, ⟨marker, expr⟩, right⟩, he, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨p, q, _, _, _, hl, hi, hr, _⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨⟨_, ⟨⟩⟩, hp, rfl⟩ := (Doc.eval_map_hit (y := left)).mp hl
  obtain ⟨start, _, _, ho, hy, _⟩ := Doc.eval_seq_hit.mp hp
  obtain rfl : p = start := by
    rw [Doc.eval_look] at hy
    simp only [lookReply] at hy
    split at hy <;> grind
  obtain ⟨_, _, inner, hd, hx, _⟩ := (Doc.eval_seq_hit (x := marker) (y := expr)).mp hi
  obtain ⟨dots, ht, rfl⟩ := Doc.eval_mapWithContext_hit.mp hd
  obtain ⟨hb, hk, rfl, _⟩ := Read.normalToken_hit ht
  obtain ⟨hc, hu, rfl, _⟩ := requiredRight_hit hr
  rw [Doc.eval] at ho
  split at ho
  · contradiction
  next t hs =>
    split at ho
    next h =>
      cases ho
      exact ⟨rfl, _, dots, right, expr, q, inner, hs, h.1, hb, hk, jsxSpreadOperand_hit.mp hx,
        hc, hu, rfl, rfl⟩
    · contradiction

theorem jsxAttributes_hit (hit : eval src call ctx pos jsxAttributes = .hit value stop tr) :
    ∃ xs : List Node, pos + xs.length ≤ stop ∧
      value = Node.inContext ctx ⟨(xs.head?.map (·.span.start)).getD pos, stop⟩ .jsxAttributes
        (.many ⟨⟨pos, stop⟩, xs, false⟩ .nil) := by
  obtain ⟨_, _, hm, _⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ha, hr, _⟩ := eval_seq_hit.mp hp
  obtain ⟨_, _, _, hs, hb, _⟩ := eval_seq_hit.mp hr
  rw [eval_here] at ha hb
  cases ha
  cases hb
  exact ⟨values, (eval_many_hit.mp hs).2.bounds, rfl⟩

end Spec.TypeScript.Full
