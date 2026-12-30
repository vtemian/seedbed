import Spec.PHP.Initial
import Spec.PHP.Opening

namespace Spec.PHP.Initial

def located (pos : Nat) (item : Kind × Nat) : Token :=
  ⟨item.1, pos, pos + item.2⟩

def nextOutside (src : Source) (pos : Nat) : Token :=
  if src.isEmpty then ⟨.eof, pos, pos⟩ else located pos (outside src)

theorem outside_bounds {src : Source} (ne : src ≠ []) :
    0 < (outside src).2 ∧ (outside src).2 ≤ src.length := by
  unfold outside
  cases ho : opening src with
  | some p =>
    obtain ⟨k, n⟩ := p
    obtain ⟨lo, hi⟩ := opening_progress ho
    cases k <;> exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 3) lo, hi⟩
  | none =>
    refine ⟨?_, htmlWidth_le src⟩
    cases src with
    | nil => contradiction
    | cons b bs => simp [htmlWidth, ho]

theorem nextOutside_bounds {src : Source} (ne : src ≠ []) (pos : Nat) :
    pos < (nextOutside src pos).stop ∧ (nextOutside src pos).stop ≤ pos + src.length := by
  have he : ¬src.isEmpty := by simpa
  obtain ⟨lo, hi⟩ := outside_bounds ne
  rw [nextOutside, ite_eq_right he]
  exact ⟨Nat.lt_add_of_pos_right lo, Nat.add_le_add_left hi pos⟩

theorem nextOutside_eof (src : Source) (pos : Nat) :
    (nextOutside src pos).kind = .eof ↔ src = [] := by
  cases src with
  | nil => simp [nextOutside]
  | cons b bs =>
    simp only [nextOutside, List.isEmpty_cons, Bool.false_eq_true, ite_false, located]
    unfold outside
    split <;> simp

end Spec.PHP.Initial
