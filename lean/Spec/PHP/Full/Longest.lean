import Spec.PHP.Full.Lookahead

namespace Spec.PHP.Full.Lookahead

open Keyword (bytes)

structure Choice where
  kind : Nat
  width : Nat
  deriving DecidableEq, Repr

def Rule (g : Goal) (tail : Source) (c : Choice) : Prop :=
  match g with
  | .amp => (tail.head? = some 36 ∧ c = ⟨409, 1⟩) ∨ (tail.take 3 = [46, 46, 46] ∧ c = ⟨409, 3⟩)
  | .fromWord => c = ⟨282, 5⟩
  | .enumName =>
    c = ⟨339, 1⟩ ∨ (starts tail (bytes "extends") ∧ c = ⟨262, 7⟩) ∨
      (starts tail (bytes "implements") ∧ c = ⟨262, 10⟩)

def choose (g : Goal) (tail : Source) : Choice :=
  match g with
  | .amp => if tail.take 3 = [46, 46, 46] then ⟨409, 3⟩ else ⟨409, 1⟩
  | .fromWord => ⟨282, 5⟩
  | .enumName =>
    if starts tail (bytes "implements") then ⟨262, 10⟩
    else if starts tail (bytes "extends") then ⟨262, 7⟩
    else ⟨339, 1⟩

variable {g : Goal} {s tail word : Source} {pos i j : Nat} {c : Choice}

theorem chosen (h : follows g tail) : Rule g tail (choose g tail) := by
  cases g <;> simp [follows, Rule, choose] at h ⊢
  · grind
  · cases starts tail (bytes "implements") <;>
      cases starts tail (bytes "extends") <;> simp

theorem strongest (h : Rule g tail c) :
    c = choose g tail ∨ c.width < (choose g tail).width := by
  cases g <;> simp only [Rule, choose] at h ⊢
  · rcases h with ⟨_, rfl⟩ | ⟨hit, rfl⟩
    · split <;> decide
    · simp [hit]
  · exact .inl h
  · rcases h with rfl | ⟨hit, rfl⟩ | ⟨hit, rfl⟩
    · split
      · decide
      · split <;> decide
    · rw [ite_eq_left hit]
      split <;> decide
    · simp [hit]

private def clear (w : Source) : Bool :=
  w.all fun b => ![9, 10, 13, 32, 47].contains b

private theorem terminator {q : Gap.States} {b : Nat} (h : (Gap.advance q b).ready) :
    Keyword.lower b ∈ [9, 10, 13, 32, 47] := by
  simp [Gap.advance, space, Gap.eol] at h
  rcases h with ((⟨_, (((rfl | rfl) | rfl) | rfl)⟩ | ⟨_, rfl | rfl⟩) | ⟨_, rfl⟩) <;> decide

private theorem no_boundary (q : Gap.States) (spells : starts tail word) (letters : clear word)
    {n : Nat} (lt : n < word.length) : (Gap.run q (tail.take (n + 1))).ready = false := by
  have room := Nat.lt_of_lt_of_le lt (starts_length spells)
  have mem : Keyword.lower tail[n] ∈ word := by
    have within : n < (tail.take word.length).length := by
      rw [List.length_take]
      exact Nat.lt_min.mpr ⟨lt, room⟩
    have h := List.mem_map_of_mem (f := Keyword.lower) (List.getElem_mem within)
    rw [beq_iff_eq.mp spells, List.getElem_take] at h
    exact h
  have ok := List.all_eq_true.mp letters _ mem
  rw [List.take_succ_eq_append_getElem room, Gap.run_append]
  apply Bool.eq_false_iff.mpr
  intro ready
  have hit := @terminator (Gap.run q (tail.take n)) tail[n] ready
  simp [hit] at ok

private theorem separate (first : Occurs g s pos i) (later : Occurs g s pos j) (lt : i < j)
    (spells : starts (s.drop (i - pos)) word) (letters : clear word) : i + word.length < j := by
  obtain ⟨p, t, rfl, _, _, _, rfl⟩ := first
  obtain ⟨r, u, eq, gap, _, _, rfl⟩ := later
  rw [Nat.add_sub_cancel_left, List.drop_left] at spells
  have order := Nat.lt_of_add_lt_add_left lt
  obtain ⟨n, length⟩ := Nat.exists_eq_add_of_lt order
  have part : r = p ++ t.take (n + 1) := by
    calc
      r = (r ++ u).take r.length := List.take_left.symm
      _ = p ++ t.take (n + 1) := by rw [← eq, length, Nat.add_assoc, List.take_length_add_append]
  have ready := Gap.trivia_iff.mpr gap
  rw [part, Gap.run_append] at ready
  rw [length, Nat.add_assoc pos, Nat.add_assoc]
  apply Nat.add_lt_add_left
  apply Nat.lt_succ_of_le
  apply Nat.le_of_not_gt
  intro inside
  rw [no_boundary _ spells letters (Nat.lt_of_add_lt_add_left inside)] at ready
  contradiction

def atChoice (g : Goal) (s : Source) (pos i : Nat) := choose g (s.drop (i - pos))

theorem ends_later (first : Occurs g s pos i) (later : Occurs g s pos j) (lt : i < j) :
    i + (atChoice g s pos i).width < j + (atChoice g s pos j).width := by
  have positive : 0 < (atChoice g s pos j).width := by
    unfold atChoice choose
    split
    · split <;> decide
    · decide
    · split
      · decide
      · split <;> decide
  have trans := fun {n : Nat} (h : n ≤ j) => Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right positive)
  cases g with
  | fromWord => exact Nat.add_lt_add_right lt 5
  | amp =>
    apply trans
    simp only [atChoice, choose]
    split
    next hit =>
      have dots : starts (s.drop (i - pos)) [46, 46, 46] := by
        apply beq_iff_eq.mpr
        rw [show [46, 46, 46].length = 3 by rfl, hit]
        rfl
      exact Nat.le_of_lt (separate first later lt dots (by decide))
    next => exact lt
  | enumName =>
    apply trans
    simp only [atChoice, choose]
    split
    next hit => exact Nat.le_of_lt (separate first later lt hit (by decide))
    next =>
      split
      next hit => exact Nat.le_of_lt (separate first later lt hit (by decide))
      next => exact lt

def Candidate (g : Goal) (s : Source) (pos i : Nat) (c : Choice) : Prop :=
  Occurs g s pos i ∧ Rule g (s.drop (i - pos)) c

theorem candidate (h : Occurs g s pos i) : Candidate g s pos i (atChoice g s pos i) := by
  refine ⟨h, chosen ?_⟩
  obtain ⟨gap, rest, rfl, _, _, yes, rfl⟩ := h
  rw [Nat.add_sub_cancel_left, List.drop_left]
  exact yes

theorem longest (h : find g pos s = some i) (other : Candidate g s pos j c) :
    (j = i ∧ c = atChoice g s pos i) ∨
    j + c.width < i + (atChoice g s pos i).width := by
  obtain ⟨valid, latest⟩ := find_iff.mp h
  have le := latest j other.1
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rcases strongest other.2 with same | short
    · exact .inl ⟨rfl, same⟩
    · exact .inr (Nat.add_lt_add_left short _)
  · have ends := ends_later other.1 valid lt
    rcases strongest other.2 with same | short
    · subst c
      exact .inr ends
    · exact .inr (Nat.lt_trans (Nat.add_lt_add_left short _) ends)

def returned (g : Goal) (pos i : Nat) (c : Choice) : Nat × Nat :=
  (c.kind, if g = .fromWord then i + c.width - 1 else pos)

def Longest (g : Goal) (s : Source) (pos i : Nat) (c : Choice) : Prop :=
  Candidate g s pos i c ∧ ∀ j d, Candidate g s pos j d → j + d.width ≤ i + c.width

theorem longest_iff : Longest g s pos i c ↔ find g pos s = some i ∧ c = atChoice g s pos i := by
  constructor
  · rintro ⟨valid, maximum⟩
    cases hit : find g pos s with
    | none => exact False.elim (absent_iff.mp hit i valid.1)
    | some j =>
      rcases longest hit valid with ⟨rfl, same⟩ | short
      · exact ⟨rfl, same⟩
      · exact False.elim (Nat.not_lt_of_ge (maximum j _ (candidate (find_iff.mp hit).1)) short)
  · rintro ⟨hit, rfl⟩
    refine ⟨candidate (find_iff.mp hit).1, fun j d other => ?_⟩
    rcases longest hit other with ⟨rfl, rfl⟩ | short
    · exact Nat.le_refl _
    · exact Nat.le_of_lt short

theorem no_candidate : find g pos s = none ↔ ∀ j d, ¬ Candidate g s pos j d := by
  rw [absent_iff]
  exact ⟨fun no j _ h => no j h.1, fun no j h => no j _ (candidate h)⟩

theorem read_longest (h : find g pos s = some i) :
    Longest g s pos i (atChoice g s pos i) ∧
    read g pos s = returned g pos i (atChoice g s pos i) := by
  refine ⟨longest_iff.mpr ⟨h, rfl⟩, ?_⟩
  rw [read.eq_def, h]
  cases g with
  | amp => simp only [returned, atChoice, choose]; split <;> rfl
  | fromWord => rfl
  | enumName =>
    by_cases h₁ : starts (s.drop (i - pos)) (bytes "implements")
    · simp [returned, atChoice, choose, excluded, h₁]
    · by_cases h₂ : starts (s.drop (i - pos)) (bytes "extends") <;>
        simp [returned, atChoice, choose, excluded, h₁, h₂]

theorem Longest.read_eq (h : Longest g s pos i c) : read g pos s = returned g pos i c := by
  obtain ⟨hit, rfl⟩ := longest_iff.mp h
  exact (read_longest hit).2

example : atChoice .enumName (bytes "#\nA\nextendsQ") 4 8 = ⟨262, 7⟩ := by decide
example : atChoice .enumName (bytes "#\nImplementsX\nA") 4 18 = ⟨339, 1⟩ := by decide
example : atChoice .fromWord (bytes " from") 5 6 = ⟨282, 5⟩ := by decide
example : atChoice .amp (bytes "/**/...") 8 12 = ⟨409, 3⟩ := by decide

end Spec.PHP.Full.Lookahead
