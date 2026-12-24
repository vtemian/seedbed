import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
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

theorem jsxOpeningFragment_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxOpeningFragment = .hit value stop tr) :
    ∃ l r, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos ctx.flags.jsxEntry.goal = .ok l ∧ l.kind = .less ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes l.span.stop .jsxTag = .ok r ∧ r.kind = .greater ∧ stop = r.span.stop ∧
      value = Node.inContext ctx ⟨l.span.start, stop⟩ .jsxOpeningFragment .nil ∧
      tr = ⟨[l, r], [⟨.jsx_opening_fragment, "open", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨l, r⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hl, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := jsxStart_hit (src := src) hl
  obtain ⟨ht, hg, rfl, rfl⟩ := jsxGreater_hit (src := src) hr
  exact ⟨l, r, hs, hk, ht, hg, rfl, rfl, rfl⟩

theorem jsxClosingFragment_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos jsxClosingFragment = .hit value stop tr) :
    ∃ l r, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild = .ok l ∧ l.kind = .lessSlash ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes l.span.stop .jsxTag = .ok r ∧ r.kind = .greater ∧ stop = r.span.stop ∧
      value = Node.inContext ctx ⟨pos, stop⟩ .jsxClosingFragment .nil ∧
      tr = ⟨[l, r], [⟨.jsx_closing_fragment, "close", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨l, r⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨q, first, _, hl, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxChild = .ok l ∧ l.kind = .lessSlash ∧
      q = l.span.stop ∧ first = { tokens := [l] } := by
    rw [Doc.eval] at hl
    split at hl <;> grind
  obtain ⟨ht, hg, rfl, rfl⟩ := jsxRight_hit (src := src) hr
  have start : l.span.start = pos :=
    (Read.scan_jsx_child (src := src) (mode := ctx.mode) hs).1
  exact ⟨l, r, hs, hk, ht, hg, rfl, by rw [← start], rfl⟩

theorem jsxFragment_spans {src : Read.Input} {d : Nat}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos jsxFragment = .hit value stop tr) :
    ∃ (opening : Node) (items : Items Node) (closing : Node) (inner : Derivation),
      opening.kind = .jsxOpeningFragment ∧ closing.kind = .jsxClosingFragment ∧
      items.span = ⟨opening.span.stop, closing.span.start⟩ ∧ closing.span.stop = stop ∧
      Repeated (Read.run grammar src d .jsx_child (ctx.enter (.jsx (.child []))))
        opening.span.stop items.values closing.span.start inner ∧
      value = Node.inContext ctx ⟨opening.span.start, stop⟩ .jsxFragment
        (.child opening (.many items (.child closing .nil))) ∧
      value.children = opening :: (items.values ++ [closing]) := by
  obtain ⟨opening, items, closing, p, q, first, inner, last, ho, hi, hc, hv, children⟩ :=
    jsxFragment_hit (src := src) hit
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxOpeningFragment = .hit opening p first at ho
  change Doc.eval src.entry src.bytes (Read.run grammar src d) (ctx.enter (.jsx (.child []))) p jsxChildren =
    .hit items q inner at hi
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx q jsxClosingFragment = .hit closing stop last at hc
  obtain ⟨span, _, _, _, trace, steps, _⟩ := jsxChildren_hit (src := src) hi
  refine ⟨opening, items, closing, trace, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := jsxOpeningFragment_hit (src := src) ho
  obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := jsxClosingFragment_hit (src := src) hc
  exact ⟨rfl, rfl, span, rfl, steps, hv, children⟩

end Spec.TypeScript.Full
