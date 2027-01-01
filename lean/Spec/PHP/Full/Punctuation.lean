import Spec.PHP.Full.Lookahead

namespace Spec.PHP.Full.Punctuation

open Keyword (bytes)

def singles : Source := bytes "!$%&()*+,-./:;<=>?@[]^{}|~"

def pairs : List (Source × Nat) :=
  [(bytes "#[", 355), (bytes "+=", 356), (bytes "-=", 357), (bytes "*=", 358),
   (bytes "/=", 359), (bytes ".=", 360), (bytes "%=", 361), (bytes "&=", 362),
   (bytes "|=", 363), (bytes "^=", 364), (bytes "||", 368), (bytes "&&", 369),
   (bytes "==", 370), (bytes "!=", 371), (bytes "<>", 371), (bytes "<=", 374),
   (bytes ">=", 375), (bytes "<<", 377), (bytes ">>", 378), (bytes "++", 379),
   ([45, 45], 380), (bytes "->", 389), (bytes "=>", 391), (bytes "::", 402),
   (bytes "??", 405), (bytes "**", 406), (bytes "|>", 408)]

def triples : List (Source × Nat) :=
  [(bytes "<<=", 365), (bytes ">>=", 366), (bytes "??=", 367), (bytes "===", 372),
   (bytes "!==", 373), (bytes "<=>", 376), (bytes "?->", 390), (bytes "...", 404),
   (bytes "**=", 407)]

def entries : List (Source × Nat) :=
  triples ++ pairs ++ singles.map (fun b => ([b], b))

theorem inventory :
    singles.length = 26 ∧ pairs.length = 27 ∧ triples.length = 9 ∧
    (entries.map Prod.fst).Nodup ∧ (pairs.map Prod.fst).all (·.length == 2) ∧
    (triples.map Prod.fst).all (·.length == 3) := by decide +kernel

variable {s key : Source} {kind width limit pos : Nat}

theorem lookup_iff : entries.lookup key = some kind ↔ (key, kind) ∈ entries := by
  constructor
  · intro h
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  · intro h
    have all : entries.all (fun e => entries.lookup e.1 == some e.2) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp all _ h)

def Match (s : Source) (kind width : Nat) : Prop :=
  ∃ text rest, (text, kind) ∈ entries ∧ s = text ++ rest ∧ width = text.length

theorem Match.bounds (h : Match s kind width) :
    0 < width ∧ width ≤ 3 ∧ width ≤ s.length := by
  obtain ⟨text, rest, mem, rfl, rfl⟩ := h
  have all : entries.all (fun e => decide (0 < e.1.length ∧ e.1.length ≤ 3)) = true := by
    decide +kernel
  obtain ⟨lo, hi⟩ := of_decide_eq_true (List.all_eq_true.mp all _ mem)
  exact ⟨lo, hi, by simp⟩

def atWidth (s : Source) (n : Nat) : Option Nat :=
  if n ≤ s.length then entries.lookup (s.take n) else none

theorem atWidth_iff : atWidth s width = some kind ↔ Match s kind width := by
  constructor
  · unfold atWidth
    split
    next le =>
      intro h
      exact ⟨s.take width, s.drop width, lookup_iff.mp h, (List.take_append_drop _ _).symm,
        by simp [Nat.min_eq_left le]⟩
    next => simp
  · rintro ⟨text, rest, mem, rfl, rfl⟩
    simpa [atWidth] using lookup_iff.mpr mem

def best (s : Source) : Nat → Option (Nat × Nat)
  | 0 => none
  | n + 1 =>
    match atWidth s (n + 1) with
    | some k => some (k, n + 1)
    | none => best s n

theorem best_iff : best s limit = some (kind, width) ↔
    Match s kind width ∧ width ≤ limit ∧ ∀ k n, Match s k n → n ≤ limit → n ≤ width := by
  induction limit with
  | zero =>
    constructor
    · simp [best]
    · rintro ⟨m, le, _⟩
      exact False.elim (Nat.not_lt_of_le le m.bounds.1)
  | succ n ih =>
    rw [best]
    cases h : atWidth s (n + 1) with
    | some k =>
      have hit := atWidth_iff.mp h
      constructor
      · rintro eq
        cases eq
        exact ⟨hit, Nat.le_refl _, fun _ _ _ le => le⟩
      · rintro ⟨m, le, high⟩
        have eq := Nat.le_antisymm le (high k _ hit (Nat.le_refl _))
        subst width
        rw [atWidth_iff.mpr m] at h
        cases h
        rfl
    | none =>
      have lower : ∀ i j, Match s i j → j ≤ n + 1 → j ≤ n := by
        intro i j m le
        apply Nat.le_of_lt_succ
        apply Nat.lt_of_le_of_ne le
        rintro rfl
        rw [atWidth_iff.mpr m] at h
        contradiction
      rw [ih]
      constructor
      · rintro ⟨m, le, high⟩
        exact ⟨m, Nat.le.step le, fun i j h' bound => high i j h' (lower i j h' bound)⟩
      · rintro ⟨m, le, high⟩
        exact ⟨m, lower _ _ m le, fun i j h' bound => high i j h' (Nat.le.step bound)⟩

theorem longest_iff : best s 3 = some (kind, width) ↔
    Match s kind width ∧ ∀ k n, Match s k n → n ≤ width := by
  rw [best_iff]
  constructor
  · rintro ⟨m, _, high⟩
    exact ⟨m, fun k n h => high k n h h.bounds.2.1⟩
  · rintro ⟨m, high⟩
    exact ⟨m, m.bounds.2.1, fun k n h _ => high k n h⟩

theorem best_none (h : best s limit = none) (m : Match s kind width) : limit < width := by
  induction limit with
  | zero => exact m.bounds.1
  | succ n ih =>
    rw [best] at h
    split at h
    · contradiction
    next miss =>
      apply Nat.lt_of_le_of_ne (ih h)
      rintro rfl
      rw [atWidth_iff.mpr m] at miss
      contradiction

theorem miss_iff : best s 3 = none ↔ ∀ k n, ¬ Match s k n := by
  constructor
  · exact fun h k n m => Nat.not_lt_of_le m.bounds.2.1 (best_none h m)
  · intro no
    cases h : best s 3 with
    | none => rfl
    | some p => exact False.elim (no _ _ (longest_iff.mp h).1)

def resolve (s : Source) (pos kind width : Nat) : Nat :=
  if kind = 38 then (Lookahead.read .amp (pos + width) (s.drop width)).1 else kind

def read (s : Source) (pos : Nat) : Option (Nat × Nat) :=
  (best s 3).map fun (k, n) => (resolve s pos k n, pos + n)

theorem read_iff {out : Nat × Nat} : read s pos = some out ↔
    ∃ k n, (Match s k n ∧ ∀ i j, Match s i j → j ≤ n) ∧ (resolve s pos k n, pos + n) = out := by
  simp only [read, Option.map_eq_some_iff, Prod.exists, longest_iff]

theorem progress {out : Nat × Nat} (h : read s pos = some out) :
    pos < out.2 ∧ out.2 ≤ pos + s.length := by
  obtain ⟨⟨k, n⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  have bounds := (longest_iff.mp hit).1.bounds
  exact ⟨Nat.lt_add_of_pos_right bounds.1, Nat.add_le_add_left bounds.2.2 _⟩

example : read (bytes "??==") 7 = some (367, 10) := by decide +kernel
example : read (bytes "?->") 2 = some (390, 5) := by decide +kernel
example : read (bytes "?-") 2 = some (63, 3) := by decide +kernel
example : read (bytes "<>") 0 = some (371, 2) := by decide +kernel
example : read (bytes "<=>") 0 = some (376, 3) := by decide +kernel
example : read (bytes "|>") 0 = some (408, 2) := by decide +kernel
example : read (bytes "&&$x") 0 = some (369, 2) := by decide +kernel
example : read (bytes "&=$x") 0 = some (362, 2) := by decide +kernel
example : read (bytes "& ...") 0 = some (409, 1) := by decide +kernel
example : read [38, 0, 36] 0 = some (410, 1) := by decide +kernel
example : read [35, 91] 0 = some (355, 2) := by decide +kernel
example : read [35] 0 = none := by decide +kernel

end Spec.PHP.Full.Punctuation
