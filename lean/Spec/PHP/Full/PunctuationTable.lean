import Spec.PHP.Full.Punctuation

namespace Spec.PHP.Full.Punctuation

structure Branch where
  pair : Nat
  third : Nat
  triple : Nat

structure Cell where
  first : Nat
  second : Nat
  branch : Branch

def empty : Branch := ⟨0, 0, 0⟩

def slot (a b : Nat) : Nat := (a * 64 + b) % 74

def find (table : List Cell) (a b : Nat) : Branch :=
  match table[slot a b]? with
  | some row => if row.first = a ∧ row.second = b then row.branch else empty
  | none => empty

def nonzero (k : Nat) : Option Nat := if k = 0 then none else some k

def Branch.extend (r : Branch) (c : Nat) : Option Nat :=
  if r.third = c then nonzero r.triple else none

def Branch.sound (r : Branch) (a b : Nat) : Bool :=
  (r.pair == 0 || entries.lookup [a, b] == some r.pair) &&
  (r.triple == 0 || entries.lookup [a, b, r.third] == some r.triple)

def covered (table : List Cell) : Source × Nat → Bool
  | ([a, b], k) => nonzero (find table a b).pair == some k
  | ([a, b, c], k) => (find table a b).extend c == some k
  | _ => true

def Valid (table : List Cell) : Prop :=
  table.all (fun r => r.branch.sound r.first r.second) = true ∧ entries.all (covered table) = true

variable {table : List Cell} {a b c k : Nat}

private theorem find_sound (h : Valid table) (a b : Nat) : (find table a b).sound a b = true := by
  unfold find
  cases he : table[slot a b]? with
  | none => rfl
  | some row =>
    dsimp only
    split
    next eq =>
      rw [← eq.1, ← eq.2]
      exact List.all_eq_true.mp h.1 row (List.mem_of_getElem? he)
    next => rfl

private theorem eq_lookup {result : Option Nat} {s : Source}
    (hit : ∀ k, result = some k → entries.lookup s = some k)
    (complete : ∀ k, (s, k) ∈ entries → result = some k) :
    result = entries.lookup s := by
  cases he : entries.lookup s with
  | some k => exact complete k (lookup_iff.mp he)
  | none =>
    cases result with
    | none => rfl
    | some k => exact False.elim (by have := hit k rfl; rw [he] at this; contradiction)

theorem pair_eq (h : Valid table) (a b : Nat) :
    nonzero (find table a b).pair = entries.lookup [a, b] := by
  apply eq_lookup
  · intro k hit
    have sound := (Bool.and_eq_true_iff.mp (find_sound h a b)).1
    simp only [Bool.or_eq_true, beq_iff_eq] at sound
    unfold nonzero at hit
    split at hit
    · contradiction
    next ne => exact (sound.resolve_left ne).trans hit
  · intro k mem
    exact beq_iff_eq.mp (List.all_eq_true.mp h.2 _ mem)

theorem triple_eq (h : Valid table) (a b c : Nat) :
    (find table a b).extend c = entries.lookup [a, b, c] := by
  apply eq_lookup
  · intro k hit
    have sound := (Bool.and_eq_true_iff.mp (find_sound h a b)).2
    simp only [Bool.or_eq_true, beq_iff_eq] at sound
    unfold Branch.extend nonzero at hit
    split at hit
    next eq =>
      rw [← eq]
      split at hit
      · contradiction
      next ne => exact (sound.resolve_left ne).trans hit
    · contradiction
  · intro k mem
    exact beq_iff_eq.mp (List.all_eq_true.mp h.2 _ mem)

def Branch.select (r : Branch) (rest : Source) : Option (Nat × Nat) :=
  match rest.head?.bind r.extend with
  | some id => some (id, 3)
  | none => (nonzero r.pair).map fun id => (id, 2)

def compound (s : Source) : Option (Nat × Nat) :=
  match atWidth s 3 with
  | some id => some (id, 3)
  | none => (atWidth s 2).map fun id => (id, 2)

theorem select_eq (h : Valid table) (a b : Nat) (rest : Source) :
    (find table a b).select rest = compound (a :: b :: rest) := by
  unfold Branch.select compound
  rw [pair_eq h]
  cases rest with
  | nil => rfl
  | cons c tail =>
    simp only [List.head?_cons, Option.bind_some, triple_eq h]
    rfl

theorem compound_hit {s : Source} {n : Nat} (h : compound s = some (k, n)) :
    best s 3 = some (k, n) ∧ k ≠ 38 := by
  have different : ∀ m, 2 ≤ m → atWidth s m = some k → k ≠ 38 := by
    intro m le hit
    obtain ⟨text, rest, mem, _, rfl⟩ := atWidth_iff.mp hit
    have all : entries.all (fun e => decide (2 ≤ e.1.length → e.2 ≠ 38)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all _ mem) le
  unfold compound at h
  rw [best]
  cases h3 : atWidth s 3 with
  | some id =>
    rw [h3] at h
    cases h
    exact ⟨rfl, different 3 (by decide) h3⟩
  | none =>
    rw [h3] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, hit, rfl, rfl⟩ := h
    exact ⟨by simp only [best, hit], different 2 (by decide) hit⟩

theorem compound_miss {s : Source} (h : compound s = none) :
    best s 3 = (atWidth s 1).map (fun id => (id, 1)) := by
  unfold compound at h
  cases h3 : atWidth s 3 <;> cases h2 : atWidth s 2 <;> cases h1 : atWidth s 1 <;>
    simp [best, h3, h2, h1] at h ⊢

end Spec.PHP.Full.Punctuation
