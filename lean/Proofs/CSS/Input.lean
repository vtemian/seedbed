import Spec.CSS.Input
import Proofs.Lexical.SourceCharacter

namespace Spec.CSS

theorem readScalar_progress {src : Source} {p : Nat} {s : Scalar}
    (h : readScalar src p = some s) : p < s.next ∧ s.next ≤ src.length := by
  unfold readScalar at h
  split at h
  next hp =>
    split at h
    next crlf =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp crlf.2
      cases h
      exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self _), hlt⟩
    next =>
      split at h
      next c width hd =>
        obtain ⟨lo, _, hi⟩ := Spec.Lexical.decode_width _ c width hd
        rw [List.length_drop] at hi
        cases h
        exact ⟨Nat.lt_add_of_pos_right lo,
          Nat.le_trans (Nat.add_le_add_left hi p) (Nat.add_sub_of_le (Nat.le_of_lt hp)).le⟩
      next =>
        cases h
        exact ⟨Nat.lt_succ_self _, hp⟩
  next => contradiction

end Spec.CSS
