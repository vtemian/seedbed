import Proofs.TypeScript.Lexical.ReadCharacter
import Proofs.TypeScript.Lexical.Validation
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.utf8

open Spec.TypeScript

def specValidation : core.result.Result Unit error.LexError → Option Diagnostic
  | .Ok _ => none
  | .Err e => some (specLexError e)

theorem validate_utf8_loop_spec (src : Slice U8) (pos : Usize) :
    validate_utf8_loop pos src ⦃ r =>
      specValidation r = validateUtf8 (specSource src) pos.val ⦄ := by
  unfold validate_utf8_loop
  step as ⟨entry, h⟩
  rw [validateUtf8_step, ← h]
  cases entry with
  | Err err => simp [specCharacter, specValidation]
  | Ok opt =>
    cases opt with
    | none => simp [specCharacter, specValidation]
    | some s =>
      have hs : sourceCharacter (specSource src) pos.val = .scalar s.value.val s.next.val := h.symm
      obtain ⟨hl, hh⟩ := sourceCharacter_progress hs
      exact validate_utf8_loop_spec src s.next
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem validate_utf8_spec (src : Slice U8) (pos : Usize) :
    validate_utf8 src pos ⦃ r =>
      specValidation r = validateUtf8 (specSource src) pos.val ⦄ :=
  validate_utf8_loop_spec src pos

theorem validate_utf8_first_error (src : Slice U8) (pos : Usize) :
    validate_utf8 src pos ⦃ r =>
      match r with
      | .Ok _ => Utf8Prefix (specSource src) pos.val (specSource src).length
      | .Err e =>
        Utf8Prefix (specSource src) pos.val (specLexError e).offset ∧
        sourceCharacter (specSource src) (specLexError e).offset = .error (specLexError e) ⦄ := by
  apply WP.spec_mono (validate_utf8_spec src pos)
  intro r h
  cases r with
  | Ok _ => exact validateUtf8_ok.mp h.symm
  | Err _ => exact validateUtf8_error.mp h.symm

end seedbed_typescript.scanner.utf8
