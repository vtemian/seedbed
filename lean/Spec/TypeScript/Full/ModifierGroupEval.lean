import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModifierGroupOrder

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {d pos stop : Nat} {ctx : Context} {r : Rule} {xs : List Node} {tr : Derivation}

theorem trailingModifiers_hit
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (trailingModifiers (r := r)) = .hit xs stop tr) :
    xs.countP isStaticModifier = 0 ∧ GroupOrder pos stop xs := by
  obtain ⟨⟨ds, ns⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hd, hn, _⟩ := Doc.eval_seq_hit.mp hp
  rw [Doc.eval_ref] at hd
  obtain ⟨_, zd, left⟩ := GroupOrder.decorators hd
  obtain ⟨zn, right⟩ := GroupOrder.nonStatic hn
  exact ⟨by simp [zd, zn], left.append right (.inl zd)⟩

theorem keywordGroups_hit
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (keywordGroups (r := r)) = .hit xs stop tr) :
    xs ≠ [] ∧ GroupOrder pos stop xs := by
  obtain ⟨⟨⟨first, more⟩, last⟩, hs, rfl⟩ := Doc.eval_map_hit.mp hit
  cases last with
  | none =>
    obtain ⟨_, _, _, hk, hm, _⟩ := Doc.eval_seq_hit.mp (Doc.eval_suffix_none.mp hs).1
    rw [Doc.eval_ref] at hk
    obtain ⟨hne, left⟩ := GroupOrder.keywords hk
    cases more with
    | none =>
      obtain ⟨_, rfl, _⟩ := Doc.eval_opt_none.mp hm
      simpa using And.intro hne left
    | some middle =>
      obtain ⟨zero, right⟩ := trailingModifiers_hit (Doc.eval_opt_some.mp hm)
      exact ⟨by simp [hne], by simpa using left.append right (.inr zero)⟩
  | some rest =>
    obtain ⟨_, _, _, hp, allow, hr, _⟩ := Doc.eval_suffix_some.mp hs
    obtain ⟨_, _, _, hk, hm, _⟩ := Doc.eval_seq_hit.mp hp
    rw [Doc.eval_ref] at hk hr
    obtain ⟨hne, left⟩ := GroupOrder.keywords hk
    obtain ⟨_, right⟩ := GroupOrder.keywords hr
    cases more with
    | none => cases allow
    | some middle =>
      obtain ⟨zm, mid⟩ := trailingModifiers_hit (Doc.eval_opt_some.mp hm)
      have zl : first.values.countP isStaticModifier = 0 := by
        simpa [List.countP_eq_zero, List.any_eq_false] using allow
      exact ⟨by simp [hne], (left.append mid (.inl zl)).append right (.inl (by simp [zl, zm]))⟩

theorem modifierGroups_hit {items : Items Node}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 3)) ctx pos (modifierGroups (r := r)) = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ items.values ≠ [] ∧
      GroupOrder pos stop items.values := by
  obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, ha, h, _⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hg, hb, _⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_here] at ha hb
  cases ha
  cases hb
  refine ⟨rfl, rfl, ?_⟩
  rw [Doc.eval] at hg
  split at hg
  · exact keywordGroups_hit hg
  · obtain ⟨⟨ds, rest⟩, decorated, rfl⟩ := Doc.eval_map_hit.mp hg
    obtain ⟨_, _, _, hd, hr, _⟩ := Doc.eval_seq_hit.mp decorated
    rw [Doc.eval_ref] at hd
    obtain ⟨hne, zero, left⟩ := GroupOrder.decorators hd
    cases rest with
    | none =>
      obtain ⟨_, rfl, _⟩ := Doc.eval_opt_none.mp hr
      simpa using And.intro hne left
    | some tail =>
      obtain ⟨_, right⟩ := keywordGroups_hit (Doc.eval_opt_some.mp hr)
      exact ⟨by simp [hne], left.append right (.inl zero)⟩

end Spec.TypeScript.Full
