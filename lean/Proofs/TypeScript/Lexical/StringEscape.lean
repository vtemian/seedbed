import Proofs.TypeScript.Lexical.LegacyEscape
import Proofs.TypeScript.Lexical.LineContinuation
import Proofs.TypeScript.Lexical.StringHex
import Proofs.TypeScript.Lexical.StringSimple
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string_escape

open Spec.TypeScript

@[step]
theorem braced_hex_spec (src : Slice U8) (first : Usize) :
    braced_hex src first ⦃ r =>
      specLex (Option.map specUnit) r = bracedHex (specSource src) first.val ⦄ := by
  unfold braced_hex bracedHex
  step as ⟨run, hr⟩
  have hl : (specSource src).length = (Slice.len src).val := by simp [specSource]
  rw [hl, ← hr]
  cases run with
  | none => simp [specLex, specLexError]
  | some run =>
    simp only [Option.map_some, escape.specHex]
    split
    · rw [ite_eq_right (by scalar_tac)]
      simp [specLex, specLexError]
    · rw [ite_eq_left (show first.val < run.next.val by scalar_tac)]
      step as ⟨stop, hs⟩
      cases stop with
      | none =>
        simp only [← hs, Option.map_none]
        split
        · rw [ite_eq_left (by scalar_tac)]
          simp [specLex, specLexError]
        · rw [ite_eq_right (by scalar_tac)]
          simp [specLex, specLexError]
      | some stop => simp [← hs, specLex, specUnit, specKind]

@[step]
theorem string_unicode_escape_spec (src : Slice U8) (pos : Usize) :
    string_unicode_escape src pos ⦃ r =>
      specLex (Option.map specUnit) r = stringUnicodeEscape (specSource src) pos.val ⦄ := by
  unfold string_unicode_escape stringUnicodeEscape
  step as ⟨pair, hp⟩
  rw [← hp]
  cases pair with
  | none => simp [specLex]
  | some start =>
    step as ⟨first, hf⟩
    simp only [Option.map_some, ← hf]
    cases first with
    | none => exact fixed_hex_spec src start 4#usize .Fixed
    | some first => exact braced_hex_spec src first

@[step]
theorem scan_escape_sequence_spec (src : Slice U8) (pos : Usize) :
    scan_escape_sequence src pos ⦃ r =>
      specLex (Option.map specUnit) r = escapeSequence (specSource src) pos.val ⦄ := by
  unfold scan_escape_sequence escapeSequence
  step as ⟨slash, hs⟩
  rw [← hs]
  cases slash with
  | none => simp [specLex]
  | some start =>
    step as ⟨line, hl⟩
    rw [← hl]
    cases line with
    | some stop => simp [specLex, specUnit, specKind]
    | none =>
      step as ⟨legacy, he⟩
      rw [← he]
      cases legacy with
      | some e =>
        obtain ⟨kind, next⟩ := e
        cases kind <;> simp [specLex, specLexError, specLegacyEscape]
      | none =>
        step as ⟨hex, hh⟩
        rw [← hh]
        rcases hex with (_ | unit) | err <;>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
        step as ⟨unicode, hu⟩
        rw [← hu]
        rcases unicode with (_ | unit) | err <;> simp [specLex]
        exact escaped_character_spec src start

end seedbed_typescript.scanner.string_escape
