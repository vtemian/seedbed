import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.JsxChildEval
import Spec.TypeScript.Full.JsxElementEval
import Spec.TypeScript.Full.JsxOpeningEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem jsxClosingElement_hit (hit : Doc.eval src.entry src.bytes call ctx pos jsxClosingElement = .hit value stop tr) :
    ∃ l name r q inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild = .ok l ∧ l.kind = .lessSlash ∧
      call .jsx_tag_name ctx l.span.stop = .hit name q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .jsxTag = .ok r ∧ r.kind = .greater ∧ stop = r.span.stop ∧
      value = Node.inContext ctx ⟨pos, stop⟩ .jsxClosingElement (.child name .nil) := by
  obtain ⟨_, _, hm, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨l, name, r⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨p, first, _, hl, ht, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl⟩ : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild = .ok l ∧ l.kind = .lessSlash ∧
      p = l.span.stop := by
    rw [Doc.eval] at hl
    split at hl <;> grind
  obtain ⟨q, inner, _, hn, hr, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp ht)
  obtain ⟨hsr, hg, rfl, _⟩ := jsxRight_hit (src := src) hr
  have start : l.span.start = pos :=
    (Read.scan_jsx_child (src := src) (mode := ctx.mode) hs).1
  exact ⟨l, name, r, q, inner, hs, hk, hn, hsr, hg, rfl, by rw [← start]⟩

theorem jsxElementTail_result {head : Node} :
    Doc.eval src.entry src.bytes call (ctx.enter (jsxChildScope (src.bytes, head))) pos jsxElementTail =
      if head.kind == .jsxSelfClosingElement then .hit none pos {}
      else Doc.eval (owner := .jsx_element) src.entry src.bytes call (ctx.enter (.jsx (.child (head.jsxName.jsxKey src.bytes)))) pos
        (.map some (.seq (.ref .jsx_children) (opt (.ref .jsx_closing_element)))) := by
  rw [jsxChildScope]
  split <;> rfl

theorem jsxElement_spans {d : Nat}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos jsxElement = .hit value stop tr) :
    value.span.stop = stop ∧ (value.kind = .jsxSelfClosingElement ∨
      ∃ (opening : Node) (items : Items Node) (closing : Node),
        opening.kind = .jsxOpeningElement ∧ closing.kind = .jsxClosingElement ∧
        jsxNamesMatch src.bytes opening.jsxName closing.jsxName = true ∧
        value.span = ⟨opening.span.start, closing.span.stop⟩ ∧
        items.span = ⟨opening.span.stop, closing.span.start⟩ ∧
        opening.span.stop + items.values.length ≤ closing.span.start ∧
        value.kind = .jsxElement ∧ value.children = opening :: (items.values ++ [closing])) := by
  obtain ⟨opening, p, first, tail, rest, ho, ht, valid, rfl, _⟩ := jsxElement_hit (src := src) hit
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxOpeningElement = .hit opening p first at ho
  obtain ⟨_, _, _, _, _, _, sc, _, _, _, _, _, span, kind, _, _⟩ := jsxOpeningElement_hit (src := src) ho
  have endHead : opening.span.stop = p := by rw [span]
  rw [jsxElementTail_result (src := src)] at ht
  cases sc with
  | true =>
    simp [kind] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨endHead, .inl kind⟩
  | false =>
    simp only [kind, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨⟨items, endTag⟩, hp, rfl⟩ := Doc.eval_map_hit.mp ht
    obtain ⟨q, inner, last, hi, he, _⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨_, closing, eq, matched⟩ := valid.resolve_left (by simp)
    cases eq
    let childCtx := ctx.enter (.jsx (.child (opening.jsxName.jsxKey src.bytes)))
    change Doc.eval src.entry src.bytes (Read.run grammar src d) childCtx p jsxChildren = .hit items q inner at hi
    have hc : Doc.eval src.entry src.bytes (Read.run grammar src d) childCtx q jsxClosingElement = .hit closing stop last :=
      Doc.eval_opt_some.mp he
    obtain ⟨range, _, bound, _⟩ := jsxChildren_hit (src := src) hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, closed⟩ := jsxClosingElement_hit (src := src) hc
    have closeSpan : closing.span = ⟨q, stop⟩ := by rw [closed]; rfl
    refine ⟨?_, .inr ⟨opening, items, closing, kind, by rw [closed]; rfl, matched, rfl,
      by rw [endHead, closeSpan]; exact range, by rw [endHead, closeSpan]; exact bound, rfl, ?_⟩⟩
    · change closing.span.stop = stop
      rw [closeSpan]
    · simp [Node.jsxPair, Node.inContext, Node.children, Fields.children]

end Spec.TypeScript.Full
