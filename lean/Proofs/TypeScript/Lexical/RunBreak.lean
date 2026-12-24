import Spec.TypeScript.Lexical.Comment

namespace Spec.TypeScript

def BreakFlag (src : Source) (pos stop : Nat) (flag : Bool) : Prop :=
  (flag = true → ∃ i n, pos ≤ i ∧ n ≤ stop ∧ lineTerminatorSequence src i = some n) ∧
  (flag = false → ∀ i, pos ≤ i → i < stop → lineTerminatorSequence src i = none)

theorem runEnd_no_line {keep : Continue}
    (hk : ∀ b bs, keep b bs = true → beforeLine b bs = true)
    {src : Source} {pos i : Nat} (lo : pos ≤ i) (hi : i < runEnd keep src pos) :
    lineTerminatorSequence src i = none := by
  cases h : readByte src pos with
  | none =>
    rw [runEnd_eof h] at hi
    exact (Nat.not_lt_of_ge lo hi).elim
  | some s =>
    rw [runEnd_step h] at hi
    split at hi
    next he =>
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · rw [← line_drop_none, byte_suffix h]
        exact Option.isNone_iff_eq_none.mp (hk _ _ he)
      · have hn : s.next = pos + 1 := by
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
          rfl
        exact runEnd_no_line hk (hn.symm ▸ lt) hi
    · exact (Nat.not_lt_of_ge lo hi).elim
termination_by src.length - pos
decreasing_by
  obtain ⟨lt, le⟩ := readByte_progress h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt

theorem runEnd_stopped {keep : Continue} {src : Source} {pos : Nat} {s : ByteStep}
    (h : readByte src (runEnd keep src pos) = some s) :
    keep s.value (src.drop s.next) = false := by
  cases he : readByte src pos with
  | none =>
    rw [runEnd_eof he, he] at h
    contradiction
  | some step =>
    rw [runEnd_step he] at h
    split at h
    · exact runEnd_stopped h
    next hk =>
      rw [he] at h
      cases h
      exact Bool.eq_false_iff.mpr hk
termination_by src.length - pos
decreasing_by
  obtain ⟨lt, le⟩ := readByte_progress he
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt

theorem lineTerminatorSequence_width {src : Source} {i n : Nat}
    (hl : lineTerminatorSequence src i = some n) : n ≤ i + 3 := by
  obtain ⟨bs, hm, he⟩ := List.mem_filterMap.mp (List.max?_mem hl)
  have bound : ∀ xs ∈ lineTerminators.map Prod.snd, xs.length ≤ 3 := by decide
  rw [(matchBytes_bounds he).1]
  exact Nat.add_le_add_left (bound bs hm) i

end Spec.TypeScript
