import Spec.PHP.Full.Digits

namespace Spec.PHP.Full.Number

def radix (marker : Nat) : Nat :=
  match marker with
  | 66 | 98 => 2
  | 79 | 111 => 8
  | 88 | 120 => 16
  | _ => 0

def Whole (s : Source) : Prop :=
  Digits 10 s ∨ ∃ marker ds, s = 48 :: marker :: ds ∧ Digits (radix marker) ds

def prefixedWidth : Source → Nat
  | 48 :: marker :: ds =>
    let n := width (radix marker) ds
    if n = 0 then 0 else n + 2
  | _ => 0

def wholeWidth (s : Source) : Nat := max (width 10 s) (prefixedWidth s)

variable {s run : Source}

theorem Whole.pos (h : Whole run) : 0 < run.length := by
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp

theorem Whole.le (ok : Whole run) (pre : run <+: s) : run.length ≤ wholeWidth s := by
  rcases ok with decimal | ⟨marker, ds, rfl, digits⟩
  · exact Nat.le_trans (decimal.le pre) (Nat.le_max_left _ _)
  obtain ⟨rest, rfl⟩ := pre
  have le := digits.le (s := ds ++ rest) ⟨rest, rfl⟩
  have pos : 0 < ds.length := by obtain ⟨_, _, rfl, _⟩ := digits; simp
  apply Nat.le_trans _ (Nat.le_max_right _ _)
  simp only [List.cons_append, prefixedWidth, List.length_cons,
    ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos le))]
  exact Nat.add_le_add_right le 2

private theorem prefixed_sound (h : 0 < prefixedWidth s) :
    ∃ run, run <+: s ∧ Whole run ∧ run.length = prefixedWidth s := by
  unfold prefixedWidth at h ⊢
  split at h
  next marker ds =>
    dsimp only at h
    split at h
    next => contradiction
    next ne =>
      obtain ⟨run, ⟨pre, ok, _⟩, len⟩ := width_sound (Nat.pos_of_ne_zero ne)
      refine ⟨48 :: marker :: run, List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, pre⟩⟩,
        Or.inr ⟨marker, run, rfl, ok⟩, ?_⟩
      simp [len, ne]
  next => contradiction

theorem whole_sound (h : 0 < wholeWidth s) :
    ∃ run, run <+: s ∧ Whole run ∧ run.length = wholeWidth s := by
  unfold wholeWidth at h ⊢
  rcases Nat.le_total (width 10 s) (prefixedWidth s) with le | le
  · rw [Nat.max_eq_right le] at h ⊢
    exact prefixed_sound h
  · rw [Nat.max_eq_left le] at h ⊢
    obtain ⟨run, ⟨pre, ok, _⟩, len⟩ := width_sound h
    exact ⟨run, pre, Or.inl ok, len⟩

theorem whole_iff :
    run <+: s ∧ Whole run ∧ run.length = wholeWidth s ↔
    run <+: s ∧ Whole run ∧ ∀ other, other <+: s → Whole other → other.length ≤ run.length := by
  constructor
  · rintro ⟨pre, ok, len⟩
    exact ⟨pre, ok, fun _ p h => by rw [len]; exact h.le p⟩
  · rintro ⟨pre, ok, largest⟩
    have le := ok.le pre
    obtain ⟨other, p, h, size⟩ := whole_sound (Nat.lt_of_lt_of_le ok.pos le)
    exact ⟨pre, ok, Nat.le_antisymm le (size ▸ largest other p h)⟩

theorem whole_miss : wholeWidth s = 0 ↔ ∀ run, run <+: s → ¬ Whole run := by
  constructor
  · intro h other pre ok
    exact (Nat.not_lt_zero _) (h ▸ Nat.lt_of_lt_of_le ok.pos (ok.le pre))
  · intro no
    by_cases zero : wholeWidth s = 0
    · exact zero
    obtain ⟨_, pre, ok, _⟩ := whole_sound (Nat.pos_of_ne_zero zero)
    exact False.elim (no _ pre ok)

theorem whole_bound (s : Source) : wholeWidth s ≤ s.length := by
  by_cases zero : wholeWidth s = 0
  · simp [zero]
  obtain ⟨_, pre, _, eq⟩ := whole_sound (Nat.pos_of_ne_zero zero)
  rw [← eq]
  exact pre.length_le

open Keyword (bytes)

example : wholeWidth (bytes "0x_1") = 1 := by decide
example : wholeWidth (bytes "0xF.2") = 3 := by decide
example : wholeWidth (bytes "0Xf_F__1") = 5 := by decide +kernel
example : wholeWidth (bytes "0b1_0_2") = 5 := by decide +kernel
example : wholeWidth (bytes "0B_0") = 1 := by decide
example : wholeWidth (bytes "0o7_8") = 3 := by decide
example : wholeWidth (bytes "0O10") = 4 := by decide
example : wholeWidth (bytes "08.0") = 2 := by decide
example : wholeWidth (bytes "07_8") = 4 := by decide
example : wholeWidth (bytes ".1") = 0 := by decide

end Spec.PHP.Full.Number
