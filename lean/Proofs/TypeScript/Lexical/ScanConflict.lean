import Proofs.TypeScript.Lexical.Predicates
import Proofs.TypeScript.Lexical.ScanLineStart
import Proofs.TypeScript.Lexical.Conflict
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.conflict

open Spec.TypeScript seedbed_typescript.scanner.run

@[step]
theorem remaining_six_spec (src : Slice U8) (pos : Usize) (byte : U8) :
    remaining_six src pos byte ⦃ r =>
      r.map (·.val) = matchBytes (specSource src) pos.val (List.replicate 6 byte.val) ⦄ := by
  unfold remaining_six
  let pair := [byte.val, byte.val]
  step as ⟨first, hf⟩
  rw [show List.replicate 6 byte.val = pair ++ (pair ++ pair) from rfl, matchBytes_append, ← hf]
  cases first with
  | none => simp
  | some second =>
    step as ⟨mid, hm⟩
    simp only [Option.map_some, Option.bind_some, matchBytes_append]
    rw [← hm]
    cases mid with
    | none => simp
    | some fourth => exact match_pair_spec src fourth byte byte

@[step]
theorem marker_byte_spec (byte : U8) :
    marker_byte byte ⦃ r => r = true ↔ byte.val ∈ markerBytes ⦄ := by
  unfold marker_byte
  split <;> simp_all [markerBytes, u8_eq_iff]
  all_goals first | decide | exact ⟨by assumption, by assumption, by assumption, by assumption⟩

@[step]
theorem scan_conflict_marker_spec (src : Slice U8) (pos : Usize) :
    scan_conflict_marker src pos ⦃ r =>
      r.map (·.val) = conflictMarker (specSource src) pos.val ⦄ := by
  unfold scan_conflict_marker conflictMarker
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | none => simp
  | some first =>
    step as ⟨marker, hm⟩
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, specByteStep, ← hm]
    cases marker
    · simp
    simp only [ite_true]
    step as ⟨line, hl⟩
    rw [← hl]
    cases line
    · simp
    simp only [ite_true]
    rw [show List.replicate 7 first.value.val =
      first.value.val :: List.replicate 6 first.value.val from rfl, matchBytes, ← he]
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, specByteStep, ite_true]
    step as ⟨last, hs⟩
    rw [← hs]
    cases last with
    | none => simp
    | some stop =>
      step as ⟨next, hn⟩
      simp only [Option.map_some, Option.bind_some, ← hn]
      cases next <;> simp [specByteStep, u8_eq_iff]
      split_ifs <;> simp_all

theorem scan_conflict_marker_iff (src : Slice U8) (pos : Usize) :
    scan_conflict_marker src pos ⦃ r => ∀ stop, r.map (·.val) = some stop ↔
      (pos.val = 0 ∨ ∃ i, lineTerminator (specSource src) i = some pos.val) ∧
      stop = pos.val + 7 ∧ ∃ b ∈ markerBytes, ∃ next rest,
        (specSource src).drop pos.val = List.replicate 7 b ++ next :: rest ∧
          (b = 61 ∨ next = 32) ⦄ := by
  apply WP.spec_mono (scan_conflict_marker_spec src pos)
  intro r hr stop
  rw [hr, conflictMarker_iff]

end seedbed_typescript.scanner.conflict
