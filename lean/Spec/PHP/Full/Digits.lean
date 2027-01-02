import Spec.PHP.Full.Keywords

namespace Spec.PHP.Full.Number

def digit (b : Nat) : Nat :=
  if 48 ≤ b ∧ b ≤ 57 then b - 48
  else if 65 ≤ b ∧ b ≤ 70 then b - 55
  else if 97 ≤ b ∧ b ≤ 102 then b - 87
  else 16

def valid (base b : Nat) : Bool := decide (base ≤ 16 ∧ digit b < base)

inductive Tail (base : Nat) : Source → Prop where
  | empty : Tail base []
  | next {c rest} : valid base c → Tail base rest → Tail base (c :: rest)
  | separated {c rest} : valid base c → Tail base rest → Tail base (95 :: c :: rest)

def Digits (base : Nat) (s : Source) : Prop :=
  ∃ c rest, s = c :: rest ∧ valid base c ∧ Tail base rest

def tailWidth (base : Nat) : Source → Nat
  | [] => 0
  | c :: cs =>
    if valid base c then tailWidth base cs + 1
    else if c = 95 then
      match cs with
      | [] => 0
      | d :: ds => if valid base d then tailWidth base ds + 2 else 0
    else 0

def width (base : Nat) : Source → Nat
  | [] => 0
  | c :: cs => if valid base c then tailWidth base cs + 1 else 0

def Longest (base : Nat) (s run : Source) : Prop :=
  run <+: s ∧ Digits base run ∧ ∀ other, other <+: s → Digits base other → other.length ≤ run.length

variable {base b : Nat} {s run : Source}

theorem digit_bound (b : Nat) : digit b ≤ 16 := by
  unfold digit
  split <;> grind

theorem separator (base : Nat) : valid base 95 = false := by
  simp [valid, digit]

theorem decimal : valid 10 b ↔ 48 ≤ b ∧ b ≤ 57 := by
  simp [valid, digit]
  split <;> grind

theorem hexadecimal : valid 16 b ↔ 48 ≤ b ∧ b ≤ 57 ∨ 65 ≤ b ∧ b ≤ 70 ∨ 97 ≤ b ∧ b ≤ 102 := by
  simp [valid, digit]
  split <;> grind

theorem binary : valid 2 b ↔ b = 48 ∨ b = 49 := by
  simp [valid, digit]
  split <;> grind

theorem octal : valid 8 b ↔ 48 ≤ b ∧ b ≤ 55 := by
  simp [valid, digit]
  split <;> grind

theorem tail_sound (base : Nat) (s : Source) :
    ∃ run, run <+: s ∧ Tail base run ∧ run.length = tailWidth base s := by
  cases s with
  | nil => exact ⟨[], List.prefix_rfl, .empty, rfl⟩
  | cons c cs =>
    rw [tailWidth.eq_def]
    dsimp only
    split
    next yes =>
      obtain ⟨run, pre, ok, size⟩ := tail_sound base cs
      exact ⟨c :: run, List.cons_prefix_cons.mpr ⟨rfl, pre⟩, .next yes ok, by simp [size]⟩
    next =>
      split
      next eq =>
        subst c
        cases cs with
        | nil => exact ⟨[], List.nil_prefix, .empty, rfl⟩
        | cons d ds =>
          dsimp only
          split
          next yes =>
            obtain ⟨run, pre, ok, size⟩ := tail_sound base ds
            exact ⟨95 :: d :: run, List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, pre⟩⟩,
              .separated yes ok, by simp [size]⟩
          next => exact ⟨[], List.nil_prefix, .empty, rfl⟩
      next => exact ⟨[], List.nil_prefix, .empty, rfl⟩

theorem Tail.extend (ok : Tail base run) (rest : Source) :
    run.length ≤ tailWidth base (run ++ rest) := by
  induction ok with
  | empty => exact Nat.zero_le _
  | next h _ ih =>
    rw [List.cons_append, tailWidth.eq_def]
    dsimp only
    rw [ite_eq_left h, List.length_cons]
    exact Nat.add_le_add_right ih _
  | separated h _ ih =>
    simp only [List.cons_append, tailWidth, separator, Bool.false_eq_true, ite_false, ite_true, h,
      List.length_cons]
    exact Nat.add_le_add_right ih 2

theorem Digits.le (ok : Digits base run) (pre : run <+: s) : run.length ≤ width base s := by
  obtain ⟨rest, rfl⟩ := pre
  obtain ⟨c, tail, rfl, h, ht⟩ := ok
  rw [List.cons_append, width, ite_eq_left h, List.length_cons]
  exact Nat.add_le_add_right (ht.extend rest) _

theorem width_sound (pos : 0 < width base s) :
    ∃ run, Longest base s run ∧ run.length = width base s := by
  cases s with
  | nil => simp [width] at pos
  | cons c cs =>
    have first : valid base c := by
      by_cases no : valid base c
      · exact no
      simp [width, no] at pos
    obtain ⟨tail, pre, ok, size⟩ := tail_sound base cs
    have eq : (c :: tail).length = width base (c :: cs) := by simp [width, first, size]
    refine ⟨c :: tail, ⟨List.cons_prefix_cons.mpr ⟨rfl, pre⟩, ⟨c, tail, rfl, first, ok⟩, ?_⟩, eq⟩
    intro other prefixRun digits
    rw [eq]
    exact digits.le prefixRun

theorem longest_iff : Longest base s run ↔
    run <+: s ∧ Digits base run ∧ run.length = width base s := by
  constructor
  · rintro ⟨pre, ok, largest⟩
    have le := ok.le pre
    have pos : 0 < run.length := by obtain ⟨_, _, rfl, _⟩ := ok; simp
    obtain ⟨other, ⟨pre', ok', _⟩, size⟩ := width_sound (Nat.lt_of_lt_of_le pos le)
    exact ⟨pre, ok, Nat.le_antisymm le (size ▸ largest other pre' ok')⟩
  · rintro ⟨pre, ok, eq⟩
    refine ⟨pre, ok, fun other pre' ok' => ?_⟩
    rw [eq]
    exact ok'.le pre'

theorem miss_iff : width base s = 0 ↔ ∀ run, run <+: s → ¬ Digits base run := by
  constructor
  · intro h other pre ok
    have le := ok.le pre
    obtain ⟨_, _, rfl, _⟩ := ok
    simp [h] at le
  · intro none
    by_cases ne : width base s = 0
    · exact ne
    obtain ⟨other, ⟨pre, ok, _⟩, _⟩ := width_sound (Nat.pos_of_ne_zero ne)
    exact False.elim (none other pre ok)

theorem Longest.take_eq (h : Longest base s run) : s.take (width base s) = run := by
  obtain ⟨⟨tail, rfl⟩, _, len⟩ := longest_iff.mp h
  rw [← len]
  exact List.take_left

theorem width_bound (base : Nat) (s : Source) : width base s ≤ s.length := by
  by_cases zero : width base s = 0
  · simp [zero]
  obtain ⟨_, ⟨pre, _⟩, eq⟩ := width_sound (Nat.pos_of_ne_zero zero)
  rw [← eq]
  exact pre.length_le

open Keyword (bytes)

example : width 10 (bytes "_12") = 0 := by decide
example : width 10 (bytes "0_8_9") = 5 := by decide
example : width 10 (bytes "1_2__3") = 3 := by decide
example : width 2 (bytes "1_0_2") = 3 := by decide
example : width 8 (bytes "7_8") = 1 := by decide
example : width 16 (bytes "f_F_a_A_") = 7 := by decide +kernel
example : width 16 [70, 95, 0, 49] = 1 := by decide

end Spec.PHP.Full.Number
