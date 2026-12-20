import Spec.TypeScript.Lexical.Line

namespace Spec.TypeScript

def lineContinuation (src : Source) (pos : Nat) : Option Nat :=
  (matchBytes src pos [92]).bind (lineTerminatorSequence src)

theorem lineContinuation_progress {src : Source} {pos stop : Nat}
    (h : lineContinuation src pos = some stop) : pos < stop ∧ stop ≤ src.length := by
  obtain ⟨start, hs, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hl, hh⟩ := lineTerminatorSequence_progress ht
  have he : start = pos + 1 := (matchBytes_bounds hs).1
  exact ⟨Nat.lt_trans (he.symm ▸ Nat.lt_succ_self _) hl, hh⟩

theorem lineContinuation_longest {src : Source} {pos stop : Nat}
    (h : lineContinuation src pos = some stop) {bs : List Nat}
    (hm : bs ∈ lineTerminators.map Prod.snd) {other : Nat}
    (he : matchBytes src pos (92 :: bs) = some other) : other ≤ stop := by
  rw [matchBytes] at he
  obtain ⟨step, hb, he⟩ := Option.bind_eq_some_iff.mp he
  split at he
  next hs =>
    simp [lineContinuation, matchBytes, hb, hs] at h
    exact lineTerminatorSequence_longest h hm he
  · contradiction

example : lineContinuation [92, 10] 0 = some 2 := by decide +kernel
example : lineContinuation [92, 13, 13] 0 = some 2 := by decide +kernel
example : lineContinuation [0, 92, 13, 10, 10] 1 = some 4 := by decide +kernel
example : lineContinuation [92, 226, 128, 168] 0 = some 4 := by decide +kernel
example : lineContinuation [92, 226, 128, 169] 0 = some 4 := by decide +kernel
example : lineContinuation [10] 0 = none := by decide +kernel
example : lineContinuation [92] 0 = none := by decide +kernel
example : lineContinuation [92, 110] 0 = none := by decide +kernel
example : lineContinuation [92, 194, 133] 0 = none := by decide +kernel
example : lineContinuation [92, 226, 128] 0 = none := by decide +kernel
example : lineContinuation [92, 10] 2 = none := by decide +kernel

end Spec.TypeScript
