import Spec.PHP.Inside

namespace Spec.PHP.Initial

def nextToken (src : Source) (pos : Nat) (script : Bool) : Option Token :=
  if script then nextInside src pos else some (nextOutside src pos)

def scriptAfter (k : Kind) : Bool := k != .html && k != .closeTag

theorem scan_empty (pos : Nat) (script : Bool) :
    scan [] pos script = some [⟨.eof, pos, pos⟩] := by
  rw [scan]
  rfl

theorem scan_step {src : Source} (ne : src ≠ []) (pos : Nat) (script : Bool) :
    match nextToken src pos script with
    | none => scan src pos script = none
    | some t =>
      pos < t.stop ∧ t.stop ≤ pos + src.length ∧
      scan src pos script =
        (scan (src.drop (t.stop - pos)) t.stop (scriptAfter t.kind)).map (t :: ·) := by
  have he : ¬src.isEmpty := by simpa
  have step : nextToken src pos script =
      (if script then inside src else some (outside src)).map (located pos) := by
    cases script <;> simp [nextToken, nextInside, nextOutside, he]
  rw [step]
  cases h : if script then inside src else some (outside src) with
  | none =>
    change scan src pos script = none
    rw [scan, ite_eq_right he]
    split at h
    next yes => simp [yes, h]
    next => contradiction
  | some p =>
    obtain ⟨k, n⟩ := p
    have bounds : 0 < n ∧ n ≤ src.length := by
      split at h
      · exact ⟨(inside_bounds h).1, (inside_bounds h).2.1⟩
      · have hb := outside_bounds ne
        rw [Option.some.inj h] at hb
        exact hb
    refine ⟨Nat.lt_add_of_pos_right bounds.1, Nat.add_le_add_left bounds.2 pos, ?_⟩
    rw [scan, ite_eq_right he]
    cases script <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
    all_goals
      rw [h]
      simp only [Option.bind_eq_bind, Option.bind_some, dite_eq_left bounds, located,
        Nat.add_sub_cancel_left, scriptAfter]
      cases scan (src.drop n) (pos + n) (k != .html && k != .closeTag) <;> rfl

end Spec.PHP.Initial
