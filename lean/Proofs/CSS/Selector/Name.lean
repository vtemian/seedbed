import Proofs.CSS.Spelling
import Spec.CSS.Selector.Name
open Aeneas Aeneas.Std Result

namespace Spec.CSS.Selector

theorem folded_step (src : Source) (p stop : Nat) :
    folded src p stop =
      if p < stop then
        match runPoint src p .name with
        | none => none
        | some s => (folded src s.next stop).map (asciiLower s.value :: ·)
      else if p = stop then some [] else none := by
  unfold folded
  rw [decode]
  split
  · cases h : runPoint src p .name with
    | none => rfl
    | some s =>
      simp only [(runPoint_progress h).1, ↓reduceDIte]
      cases decode src s.next stop <;> rfl
  · split <;> rfl

theorem folded_sound {src : Source} {p stop : Nat} {xs : List Nat}
    (h : folded src p stop = some xs) : Spelling src p stop xs := by
  rw [folded_step] at h
  split at h
  next lt =>
    split at h
    · contradiction
    next s hit =>
      have smaller := Nat.sub_lt_sub_left lt (runPoint_progress hit).1
      obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .more hit (folded_sound rest)
  · split at h
    next eq => cases h; subst p; exact .empty
    · contradiction
termination_by stop - p
decreasing_by assumption

theorem folded_iff {src : Source} {p stop : Nat} {xs : List Nat} :
    folded src p stop = some xs ↔ Spelling src p stop xs := by
  refine ⟨folded_sound, fun h => ?_⟩
  induction h with
  | empty => rw [folded_step]; simp
  | @more p q s word hit rest ih =>
    have lt : p < q := Nat.lt_of_lt_of_le (runPoint_progress hit).1
      (Nat.le_trans (Nat.le_add_right _ _) rest.length_le)
    rw [folded_step, ite_eq_left lt, hit]
    simp [ih]

theorem pseudoRole_iff {src : Source} {p stop : Nat} {r : Pseudo} :
    pseudoRole src p stop = some r ↔ Names src p stop r := by
  simp only [pseudoRole, Option.bind_eq_some_iff, folded_iff, lookup_iff, Names, and_comm]

theorem byKey_nameKey (src : Source) (p stop : Nat) :
    byKey (nameKey src p stop 1) = pseudoRole src p stop := by
  unfold nameKey pseudoRole
  cases folded src p stop with
  | none => exact byKey_zero
  | some xs => exact byKey_eq xs

theorem nameKey_zero (src : Source) (p stop : Nat) : nameKey src p stop 0 = 0 := by
  unfold nameKey
  cases folded src p stop <;> simp [fold_zero]

theorem nameKey_step (src : Source) (p stop key : Nat) :
    nameKey src p stop key =
      if p < stop then
        match runPoint src p .name with
        | none => 0
        | some s => nameKey src s.next stop (extend key (asciiLower s.value))
      else if p = stop then key else 0 := by
  unfold nameKey
  rw [folded_step]
  split
  · cases runPoint src p .name with
    | none => rfl
    | some s =>
      dsimp only
      cases folded src s.next stop <;> rfl
  · split <;> rfl

end Spec.CSS.Selector

namespace seedbed_css.selectors

open Spec.CSS

@[step]
theorem extend_spec (key : U128) (c : U32) :
    extend key c ⦃ r => r.val = Selector.extend key.val c.val ⦄ := by
  have shift : (1#u128 <<< 123#i32) = ok 10633823966279326983230456482242756608#u128 := by rfl
  unfold extend Selector.extend
  split
  · subst key
    simp
  rw [shift]
  simp
  split
  · have h : ¬ key.val < 10633823966279326983230456482242756608 := by scalar_tac
    simp [h]
  have hk : 0 < key.val ∧ key.val < 10633823966279326983230456482242756608 := by scalar_tac
  simp only [hk.1, hk.2, true_and]
  by_cases eq : c = 45#u32
  · subst c
    simp
    change (32#u128 * key : Result U128) ⦃ r => r.val = 32 * key.val ⦄
    step as ⟨prod, hp⟩
    exact hp
  have ne : c.val ≠ 45 := fun h => eq (UScalar.eq_of_val_eq h)
  simp only [ne, false_or]
  split
  · contradiction
  split
  · split
    · rw [ite_eq_left (by scalar_tac)]
      step as ⟨prod, hp⟩
      step as ⟨n, hn⟩
      have cast := core.convert.num.FromU128U32.from_val_eq n
      simp [lift, *]
      step
      scalar_tac
    · simp [show ¬ c.val ≤ 122 by scalar_tac]
  · simp [show ¬ 97 ≤ c.val by scalar_tac]

theorem name_key_loop_spec (src : Slice U8) (p stop : Usize) (key : U128) :
    name_key_loop src p stop key ⦃ r => r.val =
      Selector.nameKey (specSource src) p.val stop.val key.val ⦄ := by
  unfold name_key_loop
  rw [Selector.nameKey_step]
  split
  next lt =>
    rw [ite_eq_left (show p.val < stop.val by scalar_tac)]
    step as ⟨o, ho⟩
    simp only [run.specRun] at ho
    rw [← ho]
    cases o with
    | none => simp
    | some s =>
      have hit : runPoint (specSource src) p.val .name = some (specScalar s) := ho.symm
      have prog := (runPoint_progress hit).1
      step as ⟨d, hd⟩
      step as ⟨k, hk⟩
      simp only [Option.map_some, specScalar, ← hd, ← hk]
      split
      · subst k
        simp [Selector.nameKey_zero]
      · exact name_key_loop_spec src s.next stop k
  · rw [ite_eq_right (show ¬ p.val < stop.val by scalar_tac)]
    split
    · subst p
      simp
    · simp [show p.val ≠ stop.val by scalar_tac]
termination_by stop.val - p.val
decreasing_by exact Nat.sub_lt_sub_left (by scalar_tac) prog

@[step]
theorem name_key_spec (src : Slice U8) (p stop : Usize) :
    name_key src p stop ⦃ r => r.val = Selector.nameKey (specSource src) p.val stop.val 1 ⦄ :=
  name_key_loop_spec src p stop 1#u128

end seedbed_css.selectors
