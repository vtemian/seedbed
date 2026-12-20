import Spec.TypeScript.Lexical.Space

namespace Spec.TypeScript

def atLineStart (src : Source) (pos : Nat) : Bool :=
  pos == 0 || (decide (1 ≤ pos) && lineTerminator src (pos - 1) == some pos) ||
    (decide (3 ≤ pos) && lineTerminator src (pos - 3) == some pos)

def markerBytes : List Nat := [60, 124, 61, 62]

def conflictMarker (src : Source) (pos : Nat) : Option Nat := do
  let first ← readByte src pos
  if first.value ∈ markerBytes ∧ atLineStart src pos then
    let stop ← matchBytes src pos (List.replicate 7 first.value)
    let next ← readByte src stop
    if first.value = 61 ∨ next.value = 32 then some stop else none
  else none

theorem conflictMarker_bounds {src : Source} {pos stop : Nat}
    (h : conflictMarker src pos = some stop) : stop = pos + 7 ∧ stop < src.length := by
  unfold conflictMarker at h
  obtain ⟨first, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · obtain ⟨endPos, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next, hn, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      obtain ⟨lo, hi⟩ := readByte_progress hn
      exact ⟨by simpa using (matchBytes_bounds he).1, Nat.lt_of_lt_of_le lo hi⟩
    · contradiction
  · contradiction

theorem conflictMarker_end (src : Source) : conflictMarker src src.length = none := by
  simp [conflictMarker, readByte]

end Spec.TypeScript
