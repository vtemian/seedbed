import Proofs.TypeScript.Lexical.LineStart
import Spec.TypeScript.Lexical.Run

namespace Spec.TypeScript

private theorem read_of_drop {src : Source} {pos b : Nat} {rest : Source}
    (h : src.drop pos = b :: rest) : readByte src pos = some ⟨b, pos + 1⟩ := by
  have he := congrArg List.head? h
  simpa [readByte, List.head?_drop] using congrArg (Option.map (fun v => ByteStep.mk v (pos + 1))) he

private theorem match_of_prefix {src bytes : Source} {pos : Nat} (h : bytes <+: src.drop pos) :
    matchBytes src pos bytes = some (pos + bytes.length) := by
  rw [← List.isPrefixOf_iff_prefix, ← matchBytes_suffix, Option.isSome_iff_exists] at h
  obtain ⟨_, hm⟩ := h
  exact (matchBytes_bounds hm).1 ▸ hm

theorem conflictMarker_iff {src : Source} {pos stop : Nat} :
    conflictMarker src pos = some stop ↔
      (pos = 0 ∨ ∃ i, lineTerminator src i = some pos) ∧ stop = pos + 7 ∧
        ∃ b ∈ markerBytes, ∃ next rest, src.drop pos = List.replicate 7 b ++ next :: rest ∧
          (b = 61 ∨ next = 32) := by
  rw [← atLineStart_iff]
  constructor
  · intro h
    have hs := (conflictMarker_bounds h).1
    unfold conflictMarker at h
    obtain ⟨first, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next hc =>
      obtain ⟨last, he, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨next, hn, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next hv =>
        cases h
        have hp : List.replicate 7 first.value <+: src.drop pos := by
          rw [← List.isPrefixOf_iff_prefix, ← matchBytes_suffix, he]
          rfl
        refine ⟨hc.2, hs, first.value, hc.1, next.value, src.drop next.next, ?_, hv⟩
        rw [← byte_suffix hn, List.prefix_iff_eq_take.mp hp, List.length_replicate, hs,
          ← List.drop_drop, List.take_append_drop]
      · contradiction
    · contradiction
  · rintro ⟨hl, rfl, b, hb, next, rest, hd, hn⟩
    have hf := read_of_drop (b := b) (rest := List.replicate 6 b ++ next :: rest) hd
    have hp : List.replicate 7 b <+: src.drop pos := hd.symm ▸ List.prefix_append _ _
    have ht : src.drop (pos + 7) = next :: rest := by
      rw [← List.drop_drop, hd, List.drop_append_of_le_length (by simp)]
      simp
    unfold conflictMarker
    refine Option.bind_eq_some_iff.mpr ⟨_, hf, ?_⟩
    rw [ite_eq_left (And.intro hb hl)]
    refine Option.bind_eq_some_iff.mpr ⟨_, match_of_prefix hp, ?_⟩
    rw [List.length_replicate]
    refine Option.bind_eq_some_iff.mpr ⟨_, read_of_drop ht, ?_⟩
    exact ite_eq_left hn

end Spec.TypeScript
