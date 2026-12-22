import Spec.TypeScript.Full.JsxChildEval
import Spec.TypeScript.Full.JsxElementEval
import Spec.TypeScript.Full.JsxOpeningEval
import Spec.TypeScript.Lexical.PunctuatorSpans

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem jsxTag_greater_width (h : contextualPunctuator src pos .jsxTag .tsx = some (.greater, stop)) :
    stop = pos + 1 ∧ src.drop pos = 62 :: src.drop stop := by
  obtain ⟨bs, hm, hb, _⟩ := (contextualPunctuator_suffix h).1
  have all : ordinaryPunctuators.all (fun e => e.1 != .greater || e.2 == [62]) = true := by
    decide +kernel
  have eq := List.all_eq_true.mp all _ hm
  simp at eq
  subst bs
  exact ⟨(matchBytes_bounds hb).1, matchBytes_rebuild hb⟩

theorem jsxOpeningFragment_hit (hit : eval src call ctx pos jsxOpeningFragment = .hit value stop tr) :
    ∃ l r, scan src pos ctx.flags.jsxEntry.goal ctx.mode = .ok l ∧ l.kind = .less ∧
      scan src l.span.stop .jsxTag ctx.mode = .ok r ∧ r.kind = .greater ∧ stop = r.span.stop ∧
      value = Node.inContext ctx ⟨l.span.start, stop⟩ .jsxOpeningFragment .nil ∧
      tr = ⟨[l, r], [⟨.jsx_opening_fragment, "open", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨l, r⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hl, hr, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := jsxStart_hit hl
  obtain ⟨ht, hg, rfl, rfl⟩ := jsxGreater_hit hr
  exact ⟨l, r, hs, hk, ht, hg, rfl, rfl, rfl⟩

theorem jsxClosingFragment_hit (hit : eval src call ctx pos jsxClosingFragment = .hit value stop tr) :
    ∃ l r, scan src pos .jsxChild ctx.mode = .ok l ∧ l.kind = .lessSlash ∧
      scan src l.span.stop .jsxTag ctx.mode = .ok r ∧ r.kind = .greater ∧ stop = r.span.stop ∧
      value = Node.inContext ctx ⟨pos, stop⟩ .jsxClosingFragment .nil ∧
      tr = ⟨[l, r], [⟨.jsx_closing_fragment, "close", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨l, r⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hl, hr, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ : scan src pos .jsxChild ctx.mode = .ok l ∧ l.kind = .lessSlash ∧
      q = l.span.stop ∧ first = { tokens := [l] } := by
    rw [eval] at hl
    split at hl <;> grind
  obtain ⟨ht, hg, rfl, rfl⟩ := jsxRight_hit hr
  have start : l.span.start = pos := by
    simp only [scan, scanLeading, ↓reduceIte] at hs
    split at hs
    · contradiction
    split at hs <;> grind
  exact ⟨l, r, hs, hk, ht, hg, rfl, by rw [← start], rfl⟩

theorem jsxFragment_spans {d : Nat}
    (hit : eval src (run grammar src (d + 1)) ctx pos jsxFragment = .hit value stop tr) :
    ∃ (opening : Node) (items : Items Node) (closing : Node) (inner : Derivation),
      opening.kind = .jsxOpeningFragment ∧ closing.kind = .jsxClosingFragment ∧
      items.span = ⟨opening.span.stop, closing.span.start⟩ ∧ closing.span.stop = stop ∧
      Repeated (run grammar src d .jsx_child (ctx.enter (.jsx (.child []))))
        opening.span.stop items.values closing.span.start inner ∧
      value = Node.inContext ctx ⟨opening.span.start, stop⟩ .jsxFragment
        (.child opening (.many items (.child closing .nil))) ∧
      value.children = opening :: (items.values ++ [closing]) := by
  obtain ⟨opening, items, closing, p, q, first, inner, last, ho, hi, hc, hv, children⟩ :=
    jsxFragment_hit hit
  change eval src (run grammar src d) ctx pos jsxOpeningFragment = .hit opening p first at ho
  change eval src (run grammar src d) (ctx.enter (.jsx (.child []))) p jsxChildren =
    .hit items q inner at hi
  change eval src (run grammar src d) ctx q jsxClosingFragment = .hit closing stop last at hc
  obtain ⟨span, _, _, _, trace, steps, _⟩ := jsxChildren_hit hi
  refine ⟨opening, items, closing, trace, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := jsxOpeningFragment_hit ho
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := jsxClosingFragment_hit hc
  exact ⟨rfl, rfl, span, rfl, steps, hv, children⟩

end Spec.TypeScript.Full
