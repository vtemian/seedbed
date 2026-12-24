import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.ScopedSeq

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value head : Node} {ending : JsxTail}

theorem jsxPairIssue_valid (valid : jsxPairIssue src ctx head ending = none) :
    ending = none ∨ ∃ children closing, ending = some (children, some closing) ∧
      jsxNamesMatch src.bytes head.jsxName closing.jsxName = true := by
  cases ending with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨children, _ | closing⟩ := pair
    · simp [jsxPairIssue] at valid
    refine .inr ⟨children, closing, rfl, ?_⟩
    by_cases h : jsxNamesMatch src.bytes head.jsxName closing.jsxName = true
    · exact h
    · cases e : ctx.flags.jsxEntry <;> simp [jsxPairIssue, h, e] at valid
      split at valid <;> contradiction

theorem jsxElement_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxElement = .hit value stop tr) :
    ∃ opening q first tail rest,
      call .jsx_opening_element ctx pos = .hit opening q first ∧
      Doc.eval src.entry src.bytes call (ctx.enter (jsxChildScope (src.bytes, opening))) q jsxElementTail = .hit tail stop rest ∧
      (tail = none ∨ ∃ children closing, tail = some (children, some closing) ∧
        jsxNamesMatch src.bytes opening.jsxName closing.jsxName = true) ∧
      value = Node.jsxPair ctx opening tail ∧
      tr = { first.append rest with
        marks := ⟨.jsx_element, "tag", pos, stop⟩ :: (first.marks ++ rest.marks) } := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨⟨bytes, opening⟩, tail⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨hs, valid⟩ := Doc.eval_validate_hit.mp hp
  obtain ⟨q, _, rest, h, ending, rfl⟩ := Doc.eval_scopedSeq_hit.mp hs
  obtain ⟨_, _, first, read, ho, rfl⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_source] at read
  cases read
  exact ⟨opening, q, first, tail, rest, ho, ending, jsxPairIssue_valid valid, rfl,
    by simp [Derivation.append]⟩

theorem jsxFragment_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxFragment = .hit value stop tr) :
    ∃ opening children closing p q first inner last,
      call .jsx_opening_fragment ctx pos = .hit opening p first ∧
      call .jsx_children (ctx.enter (.jsx (.child []))) p = .hit children q inner ∧
      call .jsx_closing_fragment ctx q = .hit closing stop last ∧
      value = Node.inContext ctx ⟨opening.span.start, closing.span.stop⟩ .jsxFragment
        (.child opening (.many children (.child closing .nil))) ∧
      value.children = opening :: (children.values ++ [closing]) := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, opening, items, ending⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨hs, valid⟩ := Doc.eval_validate_hit.mp hp
  obtain ⟨_, _, _, here, pair, rfl⟩ := Doc.eval_seq_hit.mp hs
  rw [Doc.eval_here] at here
  cases here
  obtain ⟨p, first, _, ho, tail, rfl⟩ := Doc.eval_seq_hit.mp pair
  obtain ⟨q, inner, last, hi, he, rfl⟩ := Doc.eval_seq_hit.mp tail
  cases ending with
  | none => simp at valid
  | some closing =>
    exact ⟨opening, items, closing, p, q, first, inner, last, ho, hi, Doc.eval_opt_some.mp he,
      rfl, by simp [Node.inContext, Node.children, Fields.children]⟩

end Spec.TypeScript.Full
