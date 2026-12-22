import Spec.TypeScript.Fold
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {items : Items Node}

theorem statementList_hit_iff :
    eval src call ctx pos statementList = .hit items stop tr ↔
      items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧
      items.values.length ≤ src.length - pos ∧
      ∃ inner, Repeated (call .statement_list_item ctx) pos items.values stop inner ∧
        tr = { inner with marks := ⟨.statement_list, "items", pos, stop⟩ :: inner.marks } := by
  constructor
  · intro hit
    obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
    obtain ⟨_, _, _, ha, hr, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨_, inner, _, hs, hb, rfl⟩ := eval_seq_hit.mp hr
    rw [eval_here] at ha hb
    cases ha
    cases hb
    obtain ⟨bound, steps⟩ := eval_many_hit.mp hs
    exact ⟨rfl, rfl, bound, inner, steps, by simp [Derivation.append]⟩
  · rintro ⟨span, trailing, bound, inner, steps, rfl⟩
    refine eval_tag_hit.mpr ⟨rfl, inner, ?_, rfl⟩
    refine eval_map_hit.mpr ⟨(pos, items.values, stop), ?_, ?_⟩
    · refine eval_seq_hit.mpr ⟨pos, {}, inner, rfl, ?_, rfl⟩
      exact eval_seq_hit.mpr ⟨stop, inner, {}, eval_many_hit.mpr ⟨bound, steps⟩, rfl,
        by simp [Derivation.append]⟩
    · change items = ⟨⟨pos, stop⟩, items.values, false⟩
      rw [← span, ← trailing]

theorem statementList_hit (hit : eval src call ctx pos statementList = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ pos + items.values.length ≤ stop ∧
      call .statement_list_item ctx stop = .fail .miss ∧
      ∃ inner, Repeated (call .statement_list_item ctx) pos items.values stop inner ∧
        tr = { inner with marks := ⟨.statement_list, "items", pos, stop⟩ :: inner.marks } := by
  obtain ⟨span, trailing, _, inner, steps, trace⟩ := statementList_hit_iff.mp hit
  exact ⟨span, trailing, steps.bounds, steps.last_miss, inner, steps, trace⟩

end Spec.TypeScript.Full
