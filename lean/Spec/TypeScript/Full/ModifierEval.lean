import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem modifierKeywords_distinct :
    ((modifierKeywords ++ [staticModifier]).map Leaf.token).Nodup ∧
    ((modifierKeywords ++ [staticModifier]).map (fun leaf => leaf.label.val)).Nodup ∧
    ((modifierKeywords ++ [staticModifier]).map Leaf.kind).Nodup := by decide +kernel

private theorem modifierChoice_hit {xs : List (Leaf .modifier)}
    (hit : eval src call ctx pos (xs.foldr (fun leaf rest => .choice (modifierForm leaf) rest)
      (modifierForm staticModifier)) = .hit value stop tr) :
    ∃ leaf ∈ xs ++ [staticModifier], eval src call ctx pos (modifierForm leaf) = .hit value stop tr := by
  induction xs with
  | nil => exact ⟨staticModifier, by simp, hit⟩
  | cons x xs ih =>
    rw [List.foldr_cons, eval] at hit
    split at hit
    · obtain ⟨leaf, hm, he⟩ := ih hit
      exact ⟨leaf, List.mem_cons_of_mem _ hm, he⟩
    · exact ⟨x, by simp, hit⟩

theorem modifier_match (hit : eval src call ctx pos modifier = .hit value stop tr) :
    ∃ t leaf, scan src pos .normal ctx.mode = .ok t ∧ leaf ∈ modifierKeywords ++ [staticModifier] ∧
      t.kind = leaf.token ∧ (ctx.flags.typeProbe = false → t.flags = .plain) ∧
      eval src call ctx t.span.stop (.look (modifierFollow t.kind)) = .hit () t.span.stop {} ∧
      leaf.hit ctx pos t = .hit value stop tr := by
  obtain ⟨leaf, hm, he⟩ := modifierChoice_hit (xs := modifierKeywords) hit
  obtain ⟨_, _, ha, rfl⟩ := eval_tag_hit.mp he
  obtain ⟨t, hv, rfl⟩ := eval_mapWithContext_hit.mp ha
  obtain ⟨hs, hi⟩ := eval_validate_hit.mp hv
  obtain ⟨⟨_, ⟨⟩⟩, hp, rfl⟩ := eval_map_hit.mp hs
  obtain ⟨_, _, rest, ht, hg, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hscan, hk, rfl, rfl⟩ := normalToken_hit ht
  have zero : stop = t.span.stop ∧ rest = {} := by
    rw [eval] at hg
    split at hg <;> grind
  obtain ⟨rfl, rfl⟩ := zero
  refine ⟨t, leaf, hscan, hm, hk, ?_, by rw [hk]; exact hg, rfl⟩
  intro strict
  cases hf : t.flags with
  | mk fixed braced =>
    cases fixed <;> cases braced <;> simp [hf, strict] at hi <;> rfl

theorem modifier_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos modifier = .hit value stop tr) :
    ∃ t leaf, scan src pos .normal ctx.mode = .ok t ∧ leaf ∈ modifierKeywords ++ [staticModifier] ∧
      t.kind = leaf.token ∧ t.flags = .plain ∧
      eval src call ctx t.span.stop (.look (modifierFollow t.kind)) = .hit () t.span.stop {} ∧
      leaf.hit ctx pos t = .hit value stop tr := by
  obtain ⟨t, leaf, hs, hm, hk, hf, hg, he⟩ := modifier_match hit
  exact ⟨t, leaf, hs, hm, hk, hf strict, hg, he⟩

theorem modifier_static_iff {t : Token} (hs : scan src pos .normal ctx.mode = .ok t)
    (hit : eval src call ctx pos modifier = .hit value stop tr) :
    value.kind = .staticKeyword ↔ t.kind = .kwStatic := by
  have static : ∀ leaf ∈ modifierKeywords ++ [staticModifier],
      leaf.kind = .staticKeyword ↔ leaf.token = .kwStatic := by decide +kernel
  obtain ⟨_, leaf, ht, hm, hk, _, _, he⟩ := modifier_match hit
  rw [hs] at ht
  cases ht
  cases he
  rw [hk]
  exact static leaf hm

end Spec.TypeScript.Full
