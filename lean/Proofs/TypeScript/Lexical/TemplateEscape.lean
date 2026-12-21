import Proofs.TypeScript.Lexical.StringEscape
import Proofs.TypeScript.Lexical.TemplateInvalid
import Spec.TypeScript.Lexical.TemplateValidity
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

def specUnit : TemplateUnit → Spec.TypeScript.TemplateUnit
  | .Decoded u => .decoded (string_escape.specUnit u)
  | .Invalid span issue => .invalid (specSpan span) (specLexError issue)

@[step]
theorem scan_template_escape_spec (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_template_escape src pos tagged ⦃ r =>
      specLex (Option.map specUnit) r = templateEscape (specSource src) pos.val tagged ⦄ := by
  unfold scan_template_escape templateEscape
  step as ⟨escape, he⟩
  rw [← he]
  cases escape with
  | Ok opt => cases opt <;> simp [specLex, specUnit]
  | Err err =>
    cases tagged with
    | false => simp [specLex]
    | true =>
      simp only [specLex, ↓reduceIte]
      step as ⟨stop, hs⟩
      rw [← hs]
      cases stop <;> simp [specUnit, specSpan]

theorem template_escape_recovery (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_template_escape src pos tagged ⦃ r => ∀ span issue,
      r = .Ok (some (.Invalid span issue)) →
      tagged = true ∧ span.start = pos ∧ pos.val < span.stop.val ∧
      span.stop.val ≤ (specSource src).length ∧
      AsciiRange (specSource src) pos.val span.stop.val ∧
      (scan_template_escape src pos false ⦃ strict => strict = .Err issue ⦄) ⦄ := by
  apply WP.spec_mono (scan_template_escape_spec src pos tagged)
  rintro _ he span issue rfl
  have h : templateEscape (specSource src) pos.val tagged =
      .ok (some (.invalid (specSpan span) (specLexError issue))) := he.symm
  obtain ⟨ht, herr, hs, hstop⟩ := templateEscape_invalid.mp h
  obtain ⟨lo, hi, ha⟩ := invalidTemplateEnd_valid hstop
  refine ⟨ht, (UScalar.eq_equiv _ _).mpr hs, lo, hi, ha, ?_⟩
  apply WP.spec_mono (scan_template_escape_spec src pos false)
  intro strict hstrict
  simp only [templateEscape, herr, Bool.false_eq_true, ↓reduceIte] at hstrict
  cases strict with
  | Ok => contradiction
  | Err e => exact congrArg _ (specLexError_injective (Except.error.inj hstrict))

end seedbed_typescript.scanner.template
