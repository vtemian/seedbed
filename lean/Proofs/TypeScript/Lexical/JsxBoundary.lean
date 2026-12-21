import Proofs.TypeScript.Lexical.Literal
import Proofs.TypeScript.Lexical.StringFlags
import Spec.TypeScript.Lexical.JsxAttributeString
import Spec.TypeScript.Lexical.JsxDelimiter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.jsx

open Spec.TypeScript

@[step]
theorem scan_jsx_delimiter_spec (src : Slice U8) (pos : Usize) :
    scan_jsx_delimiter src pos ⦃ r => r.map specLexeme = jsxDelimiter (specSource src) pos.val ⦄ := by
  unfold scan_jsx_delimiter jsxDelimiter
  step as ⟨close, hc⟩
  erw [← hc]
  cases close with
  | some stop => simp [specLexeme, specTokenKind]
  | none =>
    simp only [Option.map_none]
    step as ⟨angle, ha⟩
    erw [← ha]
    cases angle with
    | some stop => simp [specLexeme, specTokenKind]
    | none =>
      simp only [Option.map_none]
      step as ⟨brace, hb⟩
      erw [← hb]
      cases brace <;> simp [specLexeme, specTokenKind]

private theorem attribute_body_loop_spec (pos : Usize) (src : Slice U8) (start : Usize)
    (byte : U8) (quote : Spec.TypeScript.StringQuote) (hq : byte.val = quote.byte) :
    attribute_body_loop pos src start byte ⦃ r => specLex (Option.map specSpan) r =
      jsxAttributeBody (specSource src) start.val pos.val quote ⦄ := by
  unfold attribute_body_loop jsxAttributeBody
  dsimp only
  step as ⟨entry, he⟩
  cases entry with
  | none =>
    rw [runEnd_eof he.symm, ← he]
    simp [specLex, specLexError]
  | some s =>
    have hs : readByte (specSource src) pos.val = some (specByteStep s) := he.symm
    obtain ⟨hl, hh⟩ := readByte_progress hs
    rw [runEnd_step hs]
    simp only [specByteStep, beforeQuote, bne_iff_ne, u8_eq_iff, hq]
    split
    next h => simp [h, hs, specLex, specSpan, specByteStep]
    · exact attribute_body_loop_spec s.next src start byte quote hq
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem scan_jsx_attribute_string_spec (src : Slice U8) (pos : Usize) :
    scan_jsx_attribute_string src pos ⦃ r =>
      specLex (Option.map specSpan) r = jsxAttributeString (specSource src) pos.val ⦄ := by
  unfold scan_jsx_attribute_string jsxAttributeString
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | none => simp [specLex]
  | some pair =>
    obtain ⟨quote, first⟩ := pair
    simp only [Option.map_some]
    step as ⟨byte, hb⟩
    exact attribute_body_loop_spec first src pos byte _ hb

theorem jsx_attribute_bytes (src : Slice U8) (pos : Usize) :
    scan_jsx_attribute_string src pos ⦃ r => ∀ span, r = .Ok (some span) →
      ∃ q : Spec.TypeScript.StringQuote, ∃ body : Source, q.byte ∉ body ∧
        (specSpan span).bytes (specSource src) = q.byte :: (body ++ [q.byte]) ⦄ := by
  apply WP.spec_mono (scan_jsx_attribute_string_spec src pos)
  rintro _ h span rfl
  exact jsxAttributeString_bytes h.symm

theorem jsx_attribute_error (src : Slice U8) (pos : Usize) :
    scan_jsx_attribute_string src pos ⦃ r => ∀ e, r = .Err e →
      specLexError e = ⟨.unterminatedString, (specSource src).length⟩ ∧
      ∃ q start, stringStart (specSource src) pos.val = some (q, start) ∧
        q.byte ∉ (specSource src).drop start ⦄ := by
  apply WP.spec_mono (scan_jsx_attribute_string_spec src pos)
  rintro _ h e rfl
  exact jsxAttributeString_error.mp h.symm

end seedbed_typescript.scanner.jsx
