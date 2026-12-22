import Spec.TypeScript.Full.JsxChildEval
import Spec.TypeScript.Full.JsxElementEval
import Spec.TypeScript.Full.JsxOpeningEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem jsxClosingElement_hit (hit : eval src call ctx pos jsxClosingElement = .hit value stop tr) :
    ∃ l name r q inner,
      scan src pos .jsxChild ctx.mode = .ok l ∧ l.kind = .lessSlash ∧
      call .jsx_tag_name ctx l.span.stop = .hit name q inner ∧
      scan src q .jsxTag ctx.mode = .ok r ∧ r.kind = .greater ∧ stop = r.span.stop ∧
      value = Node.inContext ctx ⟨pos, stop⟩ .jsxClosingElement (.child name .nil) := by
  obtain ⟨_, _, hm, _⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨l, name, r⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨p, first, _, hl, ht, _⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl⟩ : scan src pos .jsxChild ctx.mode = .ok l ∧ l.kind = .lessSlash ∧
      p = l.span.stop := by
    rw [eval] at hl
    split at hl <;> grind
  obtain ⟨q, inner, _, hn, hr, _⟩ := eval_seq_hit.mp (eval_cut_hit.mp ht)
  obtain ⟨hsr, hg, rfl, _⟩ := jsxRight_hit hr
  have start : l.span.start = pos := by
    simp only [scan, scanLeading, ↓reduceIte] at hs
    split at hs
    · contradiction
    split at hs <;> grind
  exact ⟨l, name, r, q, inner, hs, hk, hn, hsr, hg, rfl, by rw [← start]⟩

theorem jsxElementTail_result {head : Node} :
    eval src call (ctx.enter (jsxChildScope (src, head))) pos jsxElementTail =
      if head.kind == .jsxSelfClosingElement then .hit none pos {}
      else eval (owner := .jsx_element) src call (ctx.enter (.jsx (.child (head.jsxName.jsxKey src)))) pos
        (.map some (.seq (.ref .jsx_children) (opt (.ref .jsx_closing_element)))) := by
  rw [jsxChildScope]
  split <;> rfl

theorem jsxElement_spans {d : Nat}
    (hit : eval src (run grammar src (d + 1)) ctx pos jsxElement = .hit value stop tr) :
    value.span.stop = stop ∧ (value.kind = .jsxSelfClosingElement ∨
      ∃ (opening : Node) (items : Items Node) (closing : Node),
        opening.kind = .jsxOpeningElement ∧ closing.kind = .jsxClosingElement ∧
        jsxNamesMatch src opening.jsxName closing.jsxName = true ∧
        value.span = ⟨opening.span.start, closing.span.stop⟩ ∧
        items.span = ⟨opening.span.stop, closing.span.start⟩ ∧
        opening.span.stop + items.values.length ≤ closing.span.start ∧
        value.kind = .jsxElement ∧ value.children = opening :: (items.values ++ [closing])) := by
  obtain ⟨opening, p, first, tail, rest, ho, ht, valid, rfl, _⟩ := jsxElement_hit hit
  change eval src (run grammar src d) ctx pos jsxOpeningElement = .hit opening p first at ho
  obtain ⟨_, _, _, _, _, _, sc, _, _, _, _, _, span, kind, _, _⟩ := jsxOpeningElement_hit ho
  have endHead : opening.span.stop = p := by rw [span]
  rw [jsxElementTail_result] at ht
  cases sc with
  | true =>
    simp [kind] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨endHead, .inl kind⟩
  | false =>
    simp only [kind, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨⟨items, endTag⟩, hp, rfl⟩ := eval_map_hit.mp ht
    obtain ⟨q, inner, last, hi, he, _⟩ := eval_seq_hit.mp hp
    obtain ⟨_, closing, eq, matched⟩ := valid.resolve_left (by simp)
    cases eq
    let childCtx := ctx.enter (.jsx (.child (opening.jsxName.jsxKey src)))
    change eval src (run grammar src d) childCtx p jsxChildren = .hit items q inner at hi
    have hc : eval src (run grammar src d) childCtx q jsxClosingElement = .hit closing stop last :=
      eval_opt_some.mp he
    obtain ⟨range, _, bound, _⟩ := jsxChildren_hit hi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, closed⟩ := jsxClosingElement_hit hc
    have closeSpan : closing.span = ⟨q, stop⟩ := by rw [closed]; rfl
    refine ⟨?_, .inr ⟨opening, items, closing, kind, by rw [closed]; rfl, matched, rfl,
      by rw [endHead, closeSpan]; exact range, by rw [endHead, closeSpan]; exact bound, rfl, ?_⟩⟩
    · change closing.span.stop = stop
      rw [closeSpan]
    · simp [Node.jsxPair, Node.inContext, Node.children, Fields.children]

end Spec.TypeScript.Full
