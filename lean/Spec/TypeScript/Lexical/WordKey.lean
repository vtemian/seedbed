import Spec.TypeScript.Lexical.Keyword

namespace Spec.TypeScript

def wordStep (key code : Nat) : Nat :=
  if 0 < key ∧ key < 2 ^ 55 ∧ 97 ≤ code ∧ code ≤ 122 then 32 * key + (code - 97)
  else 0

def wordKey (value : List Nat) : Nat := value.foldl wordStep 1

def lookupWordKey (key : Nat) : Option Word :=
  wordTable.find? fun w => wordKey w.codes == key

theorem wordStep_zero (code : Nat) : wordStep 0 code = 0 := by simp [wordStep]

theorem wordTable_nonzero {w : Word} (hw : w ∈ wordTable) : wordKey w.codes ≠ 0 := by
  have h : wordTable.all (fun word => wordKey word.codes != 0) = true := by decide +kernel
  exact bne_iff_ne.mp (List.all_eq_true.mp h w hw)

private def unpack (n : Nat) : List Nat :=
  if _h : n < 32 then [] else unpack (n / 32) ++ [97 + n % 32]
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 32) (Nat.le_of_not_gt _h)) (by decide)

private theorem unpack_step {n c : Nat} (h : wordStep n c ≠ 0) :
    unpack (wordStep n c) = unpack n ++ [c] := by
  unfold wordStep at h ⊢
  split
  next hc =>
    have hd : c - 97 < 32 := Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hc.2.2.2 97) (by decide)
    have hl : 32 ≤ 32 * n + (c - 97) :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ hc.1) (Nat.le_add_right _ _)
    rw [unpack, dite_eq_right (Nat.not_lt_of_ge hl), Nat.mul_add_div (by decide : 32 > 0),
      Nat.div_eq_of_lt hd, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hd,
      Nat.add_sub_of_le hc.2.2.1]
  next hf => exact False.elim (h (ite_eq_right hf))

theorem wordFold_zero (xs : List Nat) : xs.foldl wordStep 0 = 0 := by
  induction xs <;> simp_all [wordStep_zero]

private theorem unpack_fold {n : Nat} {xs : List Nat} (h : xs.foldl wordStep n ≠ 0) :
    unpack (xs.foldl wordStep n) = unpack n ++ xs := by
  induction xs generalizing n with
  | nil => simp
  | cons c xs ih =>
    rw [List.foldl_cons] at h ⊢
    have hc : wordStep n c ≠ 0 := by
      intro hz
      exact h (by rw [hz, wordFold_zero])
    rw [ih h, unpack_step hc, List.append_assoc]
    rfl

theorem wordKey_matches {w : Word} (hw : w ∈ wordTable) (value : List Nat) :
    wordKey w.codes = wordKey value ↔ w.codes = value := by
  constructor
  · intro h
    have hw' := wordTable_nonzero hw
    have hv : wordKey value ≠ 0 := h ▸ hw'
    have he := congrArg unpack h
    unfold wordKey at he
    rw [unpack_fold hw', unpack_fold hv] at he
    exact List.append_cancel_left he
  · exact congrArg wordKey

theorem lookupWordKey_eq (value : List Nat) : lookupWordKey (wordKey value) = lookupWord value := by
  cases h : lookupWordKey (wordKey value) with
  | none =>
    apply Eq.symm
    apply List.find?_eq_none.mpr
    intro w hw he
    exact List.find?_eq_none.mp h w hw (beq_iff_eq.mpr (congrArg wordKey (beq_iff_eq.mp he)))
  | some w =>
    have hw := List.mem_of_find?_eq_some h
    have he := List.find?_some h
    exact (lookupWord_iff.mpr ⟨hw, (wordKey_matches hw value).mp (beq_iff_eq.mp he)⟩).symm

theorem lookupWordKey_iff {key : Nat} {w : Word} :
    lookupWordKey key = some w ↔ w ∈ wordTable ∧ wordKey w.codes = key := by
  constructor
  · intro h
    have he := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp he⟩
  · rintro ⟨hw, rfl⟩
    exact (lookupWordKey_eq w.codes).trans (lookupWord_iff.mpr ⟨hw, rfl⟩)

end Spec.TypeScript
