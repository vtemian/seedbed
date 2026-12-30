import Proofs.CSS.Components
import Proofs.CSS.Token
import Spec.CSS.Links
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem componentEnd_bounds (ts : List Token) {i : Nat} (live : i < ts.length) :
    i < componentEnd (componentEnds ts) i ∧ componentEnd (componentEnds ts) i ≤ ts.length := by
  obtain ⟨len, bounds⟩ := componentEnds_bounds ts
  have hit := List.getElem?_eq_getElem (show i < (componentEnds ts).length by rw [len]; exact live)
  rw [componentEnd, List.getD_eq_getElem?_getD, hit]
  exact bounds _ _ hit

end Spec.CSS

namespace seedbed_css

def specLinks (r : links.CssLinks) : List Nat :=
  Spec.CSS.Pairing.project r.slots.val.length (r.slots.val.map (·.val))

namespace links

@[step]
theorem close_for_spec (k : token.CssKind) :
    close_for k ⦃ r => r.map specKind = Spec.CSS.closeFor (specKind k) ⦄ := by
  cases k <;> simp [close_for, specKind, Spec.CSS.closeFor]

@[step]
theorem closes_spec (k next : token.CssKind) :
    closes k next ⦃ b => b = true ↔ Spec.CSS.closes (specKind k) (specKind next) ⦄ := by
  cases k <;> simp [closes, close_for, specKind, Spec.CSS.closes, Spec.CSS.closeFor]
  all_goals cases next <;> simp [token.CssKind.Insts.CoreCmpPartialEqCssKind.eq,
    token.CssKind.read_discriminant]

@[step]
theorem component_end_spec (links : CssLinks) (i : Usize) :
    component_end links i ⦃ r => r.val = Spec.CSS.componentEnd (specLinks links) i.val ⦄ := by
  unfold component_end Spec.CSS.componentEnd specLinks Spec.CSS.Pairing.project
  rw [List.getD_eq_getElem?_getD]
  dsimp only
  split
  · step as ⟨n, hn⟩
    rw [List.getElem?_eq_getElem (by simp; scalar_tac)]
    simp only [List.getElem_mapIdx, List.getElem_map, ← hn, Option.getD_some,
      Spec.CSS.Pairing.decodeEnd]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simp; scalar_tac)]
    simp

open Spec.CSS.Pairing

theorem component_links_loop_spec (ts : Slice token.Token) (slots : alloc.vec.Vec Usize)
    (top i : Usize) (p : Spec.CSS.Pairing) (bound : i.val ≤ ts.length)
    (len : slots.val.length = i.val)
    (inv : Represents (ts.val.map specToken) (slots.val.map (·.val)) top.val p) :
    component_links_loop ts slots top i ⦃ r =>
      specLinks ⟨r⟩ = (p.run ts.length ((ts.val.map specToken).drop i.val)).ends ⦄ := by
  unfold component_links_loop
  dsimp only
  split
  case isFalse =>
    have done_ : i.val = ts.length := by scalar_tac
    rw [WP.spec_ok, List.drop_eq_nil_of_le (by rw [List.length_map]; exact done_.ge)]
    change project slots.val.length _ = p.ends
    rw [inv.ends, List.length_map, len, done_]
  have lt : i.val < ts.length := by scalar_tac
  have space : slots.val.length < Usize.max := by scalar_tac
  step as ⟨t, ht⟩
  step as ⟨j, hj⟩
  step as ⟨o, ho⟩
  have hit : (ts.val.map specToken)[(slots.val.map (·.val)).length]? = some (specToken t) := by
    rw [List.length_map, len, List.getElem?_map, List.getElem?_eq_getElem lt, ← ht]
    rfl
  have drop : (ts.val.map specToken).drop i.val =
      specToken t :: (ts.val.map specToken).drop j.val := by
    rw [← List.map_drop, List.drop_eq_getElem_cons lt, hj, ← ht, List.map_cons, List.map_drop]
  rw [drop]
  let q := advance (ts.val.map specToken).length p (specToken t)
  have tail : p.run ts.length (specToken t :: (ts.val.map specToken).drop j.val) =
      q.run ts.length ((ts.val.map specToken).drop j.val) := by simp [q, run]
  rw [tail]
  cases o with
  | some close =>
    simp only [Option.isSome, ↓reduceIte]
    step with alloc.vec.Vec.push_spec slots top space as ⟨ys, more⟩
    have next := inv.opening hit (close := specKind close) ho.symm
    rw [List.length_map, len] at next
    apply component_links_loop_spec ts ys i j q (by scalar_tac) (by simp [more, len, hj])
    simpa only [more, List.map_append, List.map_singleton] using next
  | none =>
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
    have plain : Spec.CSS.closeFor (specToken t).kind = none := ho.symm
    refine WP.spec_bind (Pₘ := fun r : alloc.vec.Vec Usize × Usize =>
      r.1.val.length = i.val ∧ Represents (ts.val.map specToken)
        (r.1.val.map (·.val) ++ [j.val]) r.2.val q) ?_ ?_
    · split
      · step as ⟨a, ha⟩
        have found : (ts.val.map specToken)[top.val]? = some (specToken a) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← ha]
          rfl
        obtain ⟨close, rest, kind, pending⟩ := inv.stack.active found
        step as ⟨b, hb⟩
        change b = true ↔ Spec.CSS.closeFor (specToken a).kind = some (specToken t).kind at hb
        rw [kind, Option.some.injEq] at hb
        split
        next matched =>
          step as ⟨parent, hp⟩
          step as ⟨_, back, _, restore⟩
          have prev : (slots.val.map (·.val))[top.val]? = some parent.val := by
            rw [List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac), ← hp]
            rfl
          have next := inv.closing plain (pending.trans (by rw [hb.mp matched])) prev
          simp only [restore, alloc.vec.Vec.set_val_eq, List.length_set, List.map_set]
          exact ⟨len, by simpa only [q, List.length_map, len, hj] using next⟩
        next different =>
          have next := inv.plain plain (by
            intro k c tail eq
            rw [pending] at eq
            cases eq
            exact Ne.symm (mt hb.mpr different))
          exact (WP.spec_ok _).mpr ⟨len, by simpa only [q, List.length_map, len, hj] using next⟩
      · have empty := inv.stack.inactive (by rw [List.length_map, len]; scalar_tac)
        have next := inv.plain plain (by simp [empty])
        exact (WP.spec_ok _).mpr ⟨len, by simpa only [q, List.length_map, len, hj] using next⟩
    · rintro ⟨xs, parent⟩ ⟨length, next⟩
      step with alloc.vec.Vec.push_spec xs j (by scalar_tac) as ⟨ys, more⟩
      apply component_links_loop_spec ts ys parent j q (by scalar_tac) (by simp [more, length, hj])
      simpa only [more, List.map_append, List.map_singleton] using next
termination_by ts.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem component_links_spec (ts : Slice token.Token) :
    component_links ts ⦃ r => specLinks r = Spec.CSS.componentEnds (ts.val.map specToken) ⦄ := by
  unfold component_links
  dsimp only
  have start := Represents.empty (ts.val.map specToken)
  rw [List.length_map] at start
  step with component_links_loop_spec ts (alloc.vec.Vec.new _) (Slice.len ts) 0#usize
    .empty (Nat.zero_le _) rfl start as ⟨slots, eq⟩
  simp [eq, Spec.CSS.componentEnds]

end links
end seedbed_css
