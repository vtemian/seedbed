import Spec.TypeScript.Fold
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {tr : Derivation} {items : Items Node} {node : Node}

theorem jsxChildren_hit_iff :
    eval src call ctx pos jsxChildren = .hit items stop tr ↔
      ctx.mode = .tsx ∧ items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧
      items.values.length ≤ src.length - pos ∧
      ∃ inner, Repeated (call .jsx_child ctx) pos items.values stop inner ∧
        tr = { inner with marks := ⟨.jsx_children, "list", pos, stop⟩ :: inner.marks } := by
  constructor
  · intro hit
    obtain ⟨hen, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
    obtain ⟨_, _, _, ha, hr, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨_, inner, _, hs, hb, rfl⟩ := eval_seq_hit.mp hr
    rw [eval_here] at ha hb
    cases ha
    cases hb
    obtain ⟨bound, steps⟩ := eval_many_hit.mp hs
    exact ⟨by simpa [enabled, Rule.alts, group] using hen, rfl, rfl, bound, inner, steps,
      by simp [Derivation.append]⟩
  · rintro ⟨mode, span, trailing, bound, inner, steps, rfl⟩
    refine eval_tag_hit.mpr ⟨by simp [enabled, Rule.alts, group, mode], inner, ?_, rfl⟩
    refine eval_map_hit.mpr ⟨(pos, items.values, stop), ?_, ?_⟩
    · refine eval_seq_hit.mpr ⟨pos, {}, inner, rfl, ?_, rfl⟩
      exact eval_seq_hit.mpr ⟨stop, inner, {}, eval_many_hit.mpr ⟨bound, steps⟩, rfl,
        by simp [Derivation.append]⟩
    · change items = ⟨⟨pos, stop⟩, items.values, false⟩
      rw [← span, ← trailing]

theorem jsxChildren_hit (hit : eval src call ctx pos jsxChildren = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ pos + items.values.length ≤ stop ∧
      call .jsx_child ctx stop = .fail .miss ∧
      ∃ inner, Repeated (call .jsx_child ctx) pos items.values stop inner ∧
        tr = { inner with marks := ⟨.jsx_children, "list", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, span, trailing, _, inner, steps, trace⟩ := jsxChildren_hit_iff.mp hit
  exact ⟨span, trailing, steps.bounds, steps.last_miss, inner, steps, trace⟩

theorem jsxChildren_empty_iff :
    eval src call ctx pos jsxChildren = .hit ⟨⟨pos, pos⟩, [], false⟩ pos
      { marks := [⟨.jsx_children, "list", pos, pos⟩] } ↔
      ctx.mode = .tsx ∧ call .jsx_child ctx pos = .fail .miss := by
  constructor
  · intro hit
    exact ⟨(jsxChildren_hit_iff.mp hit).1, (jsxChildren_hit hit).2.2.2.1⟩
  · rintro ⟨mode, miss⟩
    exact jsxChildren_hit_iff.mpr ⟨mode, rfl, rfl, Nat.zero_le _, {}, .stop miss, rfl⟩

theorem jsxChild_progress (hp : pos ≤ src.length)
    (hit : run grammar src d .jsx_child ctx pos = .hit node stop tr) :
    pos < stop ∧ stop ≤ src.length :=
  Ranks.run_progress grammar_checked rfl hp hit

theorem jsxContainer_progress (hp : pos ≤ src.length)
    (hit : run grammar src d .jsx_expression ctx pos = .hit node stop tr) :
    pos < stop ∧ stop ≤ src.length :=
  Ranks.run_progress grammar_checked rfl hp hit

end Spec.TypeScript.Full
