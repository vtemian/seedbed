namespace Spec.Rust

abbrev Source := List Nat

structure ByteStep where
  value : Nat
  next : Nat
  deriving DecidableEq, Repr

def readByte (src : Source) (pos : Nat) : Option ByteStep :=
  src[pos]?.map fun value => ⟨value, pos + 1⟩

def normalize : Source → Source
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x = 13 ∧ y = 10 then 10 :: normalize rest else x :: normalize (y :: rest)

def normalizedByte (src : Source) (pos : Nat) : Option ByteStep :=
  src[pos]?.map fun value =>
    if value = 13 ∧ src[pos + 1]? = some 10 then ⟨10, pos + 2⟩
    else ⟨value, pos + 1⟩

theorem readByte_none (src : Source) (pos : Nat) :
    readByte src pos = none ↔ src.length ≤ pos := by
  simp [readByte]

theorem readByte_progress {src : Source} {pos : Nat} {b : ByteStep}
    (h : readByte src pos = some b) : pos < b.next ∧ b.next ≤ src.length := by
  unfold readByte at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hpos, _⟩ := List.getElem?_eq_some_iff.mp hv
  exact ⟨Nat.lt_succ_self _, hpos⟩

theorem normalizedByte_none (src : Source) (pos : Nat) :
    normalizedByte src pos = none ↔ src.length ≤ pos := by
  simp [normalizedByte]

theorem normalizedByte_progress {src : Source} {pos : Nat} {b : ByteStep}
    (h : normalizedByte src pos = some b) : pos < b.next ∧ b.next ≤ src.length := by
  unfold normalizedByte at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  split
  next hpair =>
    obtain ⟨hnext, _⟩ := List.getElem?_eq_some_iff.mp hpair.2
    exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self _), hnext⟩
  next =>
    obtain ⟨hpos, _⟩ := List.getElem?_eq_some_iff.mp hv
    exact ⟨Nat.lt_succ_self _, hpos⟩

theorem normalizedByte_stream (src : Source) (pos : Nat) :
    normalize (src.drop pos) =
      match normalizedByte src pos with
      | some b => b.value :: normalize (src.drop b.next)
      | none => [] := by
  by_cases hp : pos < src.length
  · rw [List.drop_eq_getElem_cons hp]
    by_cases hn : pos + 1 < src.length
    · simp only [normalizedByte, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hn,
        Option.map_some, Option.some.injEq, List.drop_eq_getElem_cons hn]
      rw [normalize]
      split
      · rfl
      · simp only [List.drop_eq_getElem_cons hn]
    · have h := Nat.le_of_not_gt hn
      simp [normalizedByte, hp, List.getElem?_eq_none h, List.drop_eq_nil_of_le h, normalize]
  · have h := Nat.le_of_not_gt hp
    rw [List.drop_eq_nil_of_le h, (normalizedByte_none src pos).mpr h]
    rfl

example : normalizedByte [13, 13, 10, 10] 0 = some ⟨13, 1⟩ := by decide

example : normalizedByte [13, 13, 10, 10] 1 = some ⟨10, 3⟩ := by decide

example : normalizedByte [13, 13, 10, 10] 3 = some ⟨10, 4⟩ := by decide

end Spec.Rust
