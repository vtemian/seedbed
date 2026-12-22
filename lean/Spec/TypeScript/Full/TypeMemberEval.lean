import Spec.TypeScript.Fold
import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {items : Items Node}

theorem memberStart_hit (hit : eval src call ctx pos memberStart = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [memberStart, eval] at hit
  split at hit
  · contradiction
  · cases hit; exact ⟨rfl, rfl⟩

theorem typeMemberStep_hit {value : Node} :
    eval src call ctx pos typeMemberStep = .hit value stop tr ↔
      eval src call ctx pos memberStart = .hit () pos {} ∧
      call .type_member ctx pos = .hit value stop tr := by
  constructor
  · intro hit
    obtain ⟨⟨⟨⟩, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
    obtain ⟨_, _, _, hs, hc, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨rfl, rfl⟩ := memberStart_hit hs
    exact ⟨hs, hc⟩
  · rintro ⟨hs, hc⟩
    exact eval_map_hit.mpr ⟨((), value), eval_seq_hit.mpr ⟨pos, {}, tr, hs, hc, rfl⟩, rfl⟩

theorem typeMemberList_hit_iff :
    eval src call ctx pos typeMemberList = .hit items stop tr ↔
      items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧
      items.values.length ≤ src.length - pos ∧
      ∃ inner, Repeated (fun p => eval src call ctx p typeMemberStep) pos items.values stop inner ∧
        tr = { inner with marks := ⟨.type_member_list, "list", pos, stop⟩ :: inner.marks } := by
  constructor
  · intro hit
    obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨_, members, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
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

theorem typeMemberList_hit (hit : eval src call ctx pos typeMemberList = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ pos + items.values.length ≤ stop ∧
      eval src call ctx stop typeMemberStep = .fail .miss ∧
      ∃ inner, Repeated (fun p => eval src call ctx p typeMemberStep) pos items.values stop inner ∧
        tr = { inner with marks := ⟨.type_member_list, "list", pos, stop⟩ :: inner.marks } := by
  obtain ⟨span, trailing, _, inner, steps, trace⟩ := typeMemberList_hit_iff.mp hit
  exact ⟨span, trailing, steps.bounds, steps.last_miss, inner, steps, trace⟩

end Spec.TypeScript.Full
