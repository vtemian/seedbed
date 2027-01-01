import Spec.PHP.Full.Lookahead

namespace Spec.PHP.Full

namespace Lookahead

theorem starts_cons (b c : Nat) (s w : Source) :
    starts (b :: s) (c :: w) = (Keyword.lower b == c && starts s w) := by
  apply Bool.eq_iff_iff.mpr
  simp [starts]

end Lookahead

namespace Visibility

def suffix : Source := Keyword.bytes "(set)"

def setter : Nat → Option Nat
  | 324 => some 327
  | 325 => some 328
  | 326 => some 329
  | _ => none

def read (kind pos : Nat) (s : Source) : Nat × Nat :=
  match setter kind with
  | none => (kind, pos)
  | some id =>
    if Lookahead.starts s suffix then (id, pos + suffix.length) else (kind, pos)

theorem setter_eq (kind : Nat) :
    setter kind = if 324 ≤ kind ∧ kind ≤ 326 then some (kind + 3) else none := by
  unfold setter
  split
  · decide
  · decide
  · decide
  · split
    · grind
    · rfl

theorem read_eq (kind pos : Nat) (s : Source) :
    read kind pos s = if 324 ≤ kind ∧ kind ≤ 326 ∧ Lookahead.starts s suffix
      then (kind + 3, pos + 5) else (kind, pos) := by
  rw [read, setter_eq]
  have size : suffix.length = 5 := rfl
  by_cases lo : 324 ≤ kind <;> by_cases hi : kind ≤ 326 <;> simp [lo, hi, size]

theorem bounds (kind pos : Nat) (s : Source) :
    pos ≤ (read kind pos s).2 ∧ (read kind pos s).2 ≤ pos + s.length := by
  rw [read_eq]
  split
  next h => exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Lookahead.starts_length h.2.2) _⟩
  next => exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

open Keyword (bytes)

example : read 324 7 (bytes "(SeT)X") = (327, 12) := by decide
example : read 325 9 (bytes "(set)") = (328, 14) := by decide
example : read 326 6 (bytes "(SET)") = (329, 11) := by decide
example : read 326 6 (bytes " (set)") = (326, 6) := by decide
example : read 326 6 [8, 115, 101, 116, 9] = (326, 6) := by decide
example : read 330 8 (bytes "(set)") = (330, 8) := by decide

end Visibility

end Spec.PHP.Full
