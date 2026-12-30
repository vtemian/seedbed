import Spec.PHP.Postorder
import Spec.PHP.Scan

namespace Spec.PHP.Initial

theorem scan_ends {src : Source} {pos : Nat} {script : Bool} {ts : List Token}
    (eq : scan src pos script = some ts) :
    ts.getLast? = some (eof (pos + src.length)) := by
  by_cases ne : src = []
  · subst src
    rw [scan_empty] at eq
    cases eq
    rfl
  have step := scan_step ne pos script
  cases h : nextToken src pos script with
  | none =>
    rw [h] at step
    change scan src pos script = none at step
    rw [step] at eq
    contradiction
  | some t =>
    rw [h] at step
    obtain ⟨lo, hi, he⟩ := step
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp (he.symm.trans eq)
    have span : t.stop - pos ≤ src.length := by
      apply Nat.sub_le_iff_le_add.mpr
      rw [Nat.add_comm]
      exact hi
    have last := scan_ends ht
    rw [List.length_drop, show t.stop + (src.length - (t.stop - pos)) = pos + src.length from
      calc
        _ = pos + ((t.stop - pos) + (src.length - (t.stop - pos))) := by
          rw [← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt lo)]
        _ = _ := by rw [Nat.add_sub_of_le span]] at last
    cases tail
    · cases last
    · exact last
termination_by src.length
decreasing_by
  rw [List.length_drop]
  exact Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt lo) span) (Nat.sub_pos_of_lt lo)

theorem parse_encoded_iff (src : Source) (tree : List Statement) :
    (parse src).map encode = .ok (encode tree) ↔ derives src tree := by
  rw [← parse_iff]
  cases parse src with
  | error => simp [Except.map]
  | ok other =>
    simp only [Except.map, Except.ok.injEq]
    exact ⟨encode_injective, congrArg encode⟩

end Spec.PHP.Initial
