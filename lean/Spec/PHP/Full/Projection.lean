import Spec.PHP.Full.Rules

namespace Spec.PHP.Full

def projectKind (id : Nat) : Option Nat :=
  if id < 413 then
    if [392, 393, 394, 397].contains id then none
    else
      let parserId := if id = 395 then 291 else if id = 396 then 59 else id
      some ((grammar.terminal parserId).getD 2)
  else some 2

private abbrev ProjectionLaws (id : Nat) : Prop :=
  (projectKind id = none ↔ id = 392 ∨ id = 393 ∨ id = 394 ∨ id = 397) ∧
  (projectKind id = some 0 ↔ id = 0) ∧
  (projectKind id).getD 2 < firstNonterminal

private theorem projected (id : Nat) : ProjectionLaws id := by
  by_cases h : id < 413
  · have all : (List.range 413).all (fun n => decide (ProjectionLaws n)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all id (List.mem_range.mpr h))
  · have ne (n : Nat) (lt : n < 413) : id ≠ n :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (Nat.le_of_not_lt h))
    simp [ProjectionLaws, projectKind, h, ne 392 (by decide), ne 393 (by decide),
      ne 394 (by decide), ne 397 (by decide), ne 0 (by decide), firstNonterminal]

theorem projectKind_skip (id : Nat) :
    projectKind id = none ↔ id = 392 ∨ id = 393 ∨ id = 394 ∨ id = 397 :=
  (projected id).1

theorem projectKind_eof (id : Nat) : projectKind id = some 0 ↔ id = 0 :=
  (projected id).2.1

theorem projectKind_bound {id symbol : Nat} (h : projectKind id = some symbol) :
    symbol < firstNonterminal := by
  have lt := (projected id).2.2
  rw [h] at lt
  exact lt

def project (id start stop : Nat) : Option Terminal :=
  (projectKind id).map fun symbol => ⟨symbol, start, stop⟩

theorem project_leaf {id start stop : Nat} {t : Terminal} (h : project id start stop = some t) :
    t.start = start ∧ t.stop = stop ∧ Derives grammar t.symbol (.leaf t) [t] := by
  obtain ⟨symbol, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, .leaf _ (projectKind_bound hs)⟩

example : project 395 0 3 = some ⟨52, 0, 3⟩ := by decide +kernel
example : project 396 4 8 = some ⟨176, 4, 8⟩ := by decide +kernel
example : project 268 10 10 = some ⟨29, 10, 10⟩ := by decide +kernel
example : project 38 7 8 = some ⟨2, 7, 8⟩ := by decide +kernel
example : projectKind 411 = some 172 := by decide +kernel
example : projectKind 413 = some 2 := by decide +kernel

end Spec.PHP.Full
