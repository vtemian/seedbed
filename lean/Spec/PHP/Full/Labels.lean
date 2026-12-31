import Spec.PHP.Tags

namespace Spec.PHP.Full.Label

def start (b : Nat) : Bool :=
  decide (65 ≤ b ∧ b ≤ 90 ∨ 97 ≤ b ∧ b ≤ 122 ∨ b = 95 ∨ 128 ≤ b ∧ b ≤ 255)

def part (b : Nat) : Bool := start b || decide (48 ≤ b ∧ b ≤ 57)

def tailEnd (src : Source) (pos : Nat) : Nat :=
  pos + ((src.drop pos).takeWhile part).length

def read (s : Source) (pos : Nat) : Option Nat :=
  match s with
  | b :: rest => if start b then some (pos + 1 + (rest.takeWhile part).length) else none
  | [] => none

def readVariable (s : Source) (pos : Nat) : Option Nat :=
  match s with
  | 36 :: rest => read rest (pos + 1)
  | _ => none

def Span (s : Source) (pos stop : Nat) : Prop :=
  ∃ b rest, b :: rest <+: s ∧ start b ∧ (∀ c ∈ rest, part c) ∧ stop = pos + 1 + rest.length

theorem tailEnd_step {src : Source} {pos : Nat} (h : pos < src.length) :
    tailEnd src pos = if part src[pos] then tailEnd src (pos + 1) else pos := by
  unfold tailEnd
  rw [List.drop_eq_getElem_cons h]
  split
  next yes =>
    rw [List.takeWhile_cons_of_pos yes, List.length_cons, Nat.add_succ, Nat.add_right_comm]
  next no => rw [List.takeWhile_cons_of_neg no]; rfl

variable {s : Source} {pos stop : Nat}

theorem span (h : read s pos = some stop) : Span s pos stop := by
  unfold read at h
  split at h
  next b rest =>
    split at h
    next first =>
      cases h
      exact ⟨b, rest.takeWhile part, List.cons_prefix_cons.mpr ⟨rfl, List.takeWhile_prefix part⟩,
        first, List.all_eq_true.mp List.all_takeWhile, rfl⟩
    next => contradiction
  next => contradiction

theorem Span.extend (h : Span s pos stop) : ∃ last, read s pos = some last ∧ stop ≤ last := by
  obtain ⟨b, rest, ⟨suffix, rfl⟩, first, all, rfl⟩ := h
  simp only [List.cons_append, read, first, ite_true, List.takeWhile_append_of_pos all, List.length_append]
  exact ⟨_, rfl, Nat.add_le_add_left (Nat.le_add_right _ _) _⟩

theorem read_iff : read s pos = some stop ↔
    Span s pos stop ∧ ∀ other, Span s pos other → other ≤ stop := by
  constructor
  · intro h
    refine ⟨span h, fun other valid => ?_⟩
    obtain ⟨_, eq, le⟩ := valid.extend
    rw [h] at eq
    cases eq
    exact le
  · rintro ⟨valid, longest⟩
    obtain ⟨last, h, le⟩ := valid.extend
    exact (Nat.le_antisymm (longest last (span h)) le) ▸ h

theorem miss_iff : read s pos = none ↔ ∀ stop, ¬ Span s pos stop := by
  constructor
  · intro h last valid
    obtain ⟨_, hit, _⟩ := valid.extend
    rw [h] at hit
    contradiction
  · intro no
    cases h : read s pos with
    | none => rfl
    | some last => exact False.elim (no last (span h))

theorem variable_iff : readVariable s pos = some stop ↔
    ∃ rest, s = 36 :: rest ∧ Span rest (pos + 1) stop ∧
      ∀ other, Span rest (pos + 1) other → other ≤ stop := by
  cases s with
  | nil => simp [readVariable]
  | cons c rest =>
    by_cases h : c = 36
    · subst c
      simp [readVariable, read_iff]
    · simp [readVariable, h]

theorem progress (h : read s pos = some stop) : pos < stop ∧ stop ≤ pos + s.length := by
  obtain ⟨b, rest, pre, _, _, rfl⟩ := span h
  have le := pre.length_le
  rw [List.length_cons] at le
  rw [Nat.add_right_comm, Nat.add_assoc]
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _), Nat.add_le_add_left le _⟩

theorem variable_progress (h : readVariable s pos = some stop) :
    pos + 2 ≤ stop ∧ stop ≤ pos + s.length := by
  unfold readVariable at h
  split at h
  next rest =>
    have bounds := progress h
    rw [Nat.add_right_comm, Nat.add_assoc] at bounds
    exact bounds
  next => contradiction

example : read [128, 57, 95, 255, 0, 65] 5 = some 9 := by decide
example : read [57, 95] 0 = none := by decide
example : readVariable [36, 95, 57, 92, 65] 7 = some 10 := by decide
example : readVariable [36, 36, 97] 0 = none := by decide

end Spec.PHP.Full.Label
