import Proofs.TypeScript.View
import Proofs.TypeScript.Lexical.Utf8
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.utf8

open Spec.TypeScript

def specCharacter : core.result.Result (Option ScalarStep) error.LexError → CharacterResult
  | .Ok (some s) => .scalar s.value.val s.next.val
  | .Ok none => .eof
  | .Err e => .error (specLexError e)

@[step]
theorem scan_source_character_spec (src : Slice U8) (pos : Usize) :
    scan_source_character src pos ⦃ r => specCharacter r = sourceCharacter (specSource src) pos.val ⦄ := by
  unfold scan_source_character sourceCharacter
  have hlen : (specSource src).length = src.length := by simp [specSource]
  rw [hlen]
  dsimp only
  split
  · rw [ite_eq_left (show src.length < pos.val by scalar_tac)]
    simp [specCharacter, specLexError]
  rw [ite_eq_right (show ¬ src.length < pos.val by scalar_tac)]
  split
  · rw [ite_eq_left (show pos.val = src.length by scalar_tac)]
    simp [specCharacter]
  rw [ite_eq_right (show pos.val ≠ src.length by scalar_tac)]
  step as ⟨entry, hs⟩
  rw [← hs]
  cases entry with
  | none => simp [specCharacter, specLexError]
  | some pair =>
    obtain ⟨value, width⟩ := pair
    have hb := (utf8Sequence_bounds hs.symm).2.2
    rw [hlen] at hb
    step as ⟨next, hn⟩
    simp [specCharacter, hn]

end seedbed_typescript.scanner.utf8
