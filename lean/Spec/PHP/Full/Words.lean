import Spec.PHP.Full.Names
import Spec.PHP.Full.Visibility

namespace Spec.PHP.Full.Word

def finish (kind pos : Nat) (rest : Source) : Nat × Nat :=
  if kind = 281 then Lookahead.read .fromWord pos rest
  else if kind = 339 then Lookahead.read .enumName pos rest
  else Visibility.read kind pos rest

def classify (src : Source) (pos : Nat) (n : Name) : Nat × Nat :=
  match n.shape with
  | .simple =>
    finish (Keyword.candidate ((src.drop pos).take (n.stop - pos))) n.stop (src.drop n.stop)
  | .separator => (403, n.stop)
  | .absolute => (263, n.stop)
  | .relative => (264, n.stop)
  | .qualified => (265, n.stop)

def read (src : Source) (pos : Nat) (property : Bool) : Option (Nat × Nat) :=
  match (if property then Label.read (src.drop pos) pos else none) with
  | some stop => some (262, stop)
  | none => (Name.read src pos).map (classify src pos)

variable {src : Source} {pos : Nat} {property : Bool} {out : Nat × Nat}

theorem read_iff : read src pos property = some out ↔
    (property = true ∧ ∃ stop, (Label.Span (src.drop pos) pos stop ∧
      ∀ j, Label.Span (src.drop pos) pos j → j ≤ stop) ∧ (262, stop) = out) ∨
    ((property = false ∨ ∀ j, ¬ Label.Span (src.drop pos) pos j) ∧
      ∃ n, Name.read src pos = some n ∧ classify src pos n = out) := by
  simp only [← Label.read_iff, ← Label.miss_iff]
  cases property <;> cases h : Label.read (src.drop pos) pos <;>
    simp [read, h, Option.map_eq_some_iff]

theorem finish_bounds (kind pos : Nat) (rest : Source) :
    pos ≤ (finish kind pos rest).2 ∧ (finish kind pos rest).2 ≤ pos + rest.length := by
  unfold finish
  split
  · exact Lookahead.read_bound _ _ _
  split
  · exact Lookahead.read_bound _ _ _
  · exact Visibility.bounds _ _ _

theorem classify_bounds {n : Name} (h : Name.read src pos = some n) :
    pos < (classify src pos n).2 ∧ (classify src pos n).2 ≤ src.length := by
  obtain ⟨lo, hi⟩ := Name.progress h
  unfold classify
  split
  · have bounds := finish_bounds (Keyword.candidate ((src.drop pos).take (n.stop - pos)))
      n.stop (src.drop n.stop)
    rw [List.length_drop, Nat.add_sub_of_le hi] at bounds
    exact ⟨Nat.lt_of_lt_of_le lo bounds.1, bounds.2⟩
  all_goals exact ⟨lo, hi⟩

theorem progress (h : read src pos property = some out) :
    pos < out.2 ∧ out.2 ≤ src.length := by
  rcases read_iff.mp h with ⟨_, stop, span, rfl⟩ | ⟨_, n, hit, rfl⟩
  · exact Name.label_bounds (stop := stop) (Label.read_iff.mpr span)
  · exact classify_bounds hit

open Keyword (bytes)

example : read (bytes "priVate(SET)") 0 false = some (327, 12) := by decide +kernel
example : read (bytes "priVate(SET)") 0 true = some (262, 7) := by decide +kernel
example : read (bytes "if\\Then") 0 true = some (262, 2) := by decide +kernel
example : read (bytes "if\\Then") 0 false = some (265, 7) := by decide +kernel
example : read (bytes "->\\if") 2 true = some (263, 5) := by decide +kernel
example : read (bytes "eChO\\") 0 false = some (291, 4) := by decide +kernel
example : read (bytes "enum extendsX") 0 false = some (262, 4) := by decide +kernel
example : read (bytes "enum E {}") 0 false = some (339, 4) := by decide +kernel
example : read (bytes "yield#\nfrom $x\nfrom $y") 0 false = some (282, 19) := by decide +kernel
example : read [0, 255, 0] 1 true = some (262, 2) := by decide +kernel
example : read [0] 0 false = none := by decide +kernel

end Spec.PHP.Full.Word
