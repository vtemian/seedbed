namespace Spec.TypeScript

abbrev Source := List Nat

structure ByteStep where
  value : Nat
  next : Nat
  deriving DecidableEq, Repr

def readByte (source : Source) (pos : Nat) : Option ByteStep :=
  source[pos]?.map fun value => ⟨value, pos + 1⟩

theorem readByte_progress {source : Source} {pos : Nat} {step : ByteStep}
    (h : readByte source pos = some step) : pos < step.next ∧ step.next ≤ source.length := by
  by_cases hp : pos < source.length
  · simp [readByte, hp] at h
    subst step
    exact ⟨Nat.lt_succ_self _, hp⟩
  · simp [readByte, List.getElem?_eq_none (Nat.le_of_not_gt hp)] at h

example : readByte [65, 0] 1 = some ⟨0, 2⟩ := by decide

example : readByte [65, 0] 2 = none := by decide

end Spec.TypeScript
