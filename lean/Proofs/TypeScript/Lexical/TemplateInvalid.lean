import Proofs.TypeScript.Lexical.Hex
import Proofs.TypeScript.Lexical.LegacyEscape
import Spec.TypeScript.Lexical.TemplateInvalid
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

private theorem template_hex_end_loop_spec (pos : Usize) (src : Slice U8) :
    template_hex_end_loop pos src ⦃ r => r.val = templateHexEnd (specSource src) pos.val ⦄ := by
  unfold template_hex_end_loop templateHexEnd
  step as ⟨byte, hb⟩
  cases byte with
  | none =>
    rw [runEnd_eof hb.symm]
    simp
  | some s =>
    have hs : readByte (specSource src) pos.val = some (specByteStep s) := hb.symm
    obtain ⟨hl, hh⟩ := readByte_progress hs
    step as ⟨digit, hd⟩
    rw [runEnd_step hs]
    simp only [specByteStep, ← hd]
    cases digit <;> simp
    exact template_hex_end_loop_spec s.next src
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem template_hex_end_spec (src : Slice U8) (pos : Usize) :
    template_hex_end src pos ⦃ r => r.val = templateHexEnd (specSource src) pos.val ⦄ :=
  template_hex_end_loop_spec pos src

@[step]
theorem template_braced_end_spec (src : Slice U8) (first : Usize) :
    template_braced_end src first ⦃ r => r.val = templateBracedEnd (specSource src) first.val ⦄ := by
  unfold template_braced_end templateBracedEnd
  step as ⟨last, hl⟩
  step as ⟨close, hc⟩
  rw [← hl, ← hc]
  cases close <;> simp

@[step]
theorem invalid_template_end_spec (src : Slice U8) (pos : Usize) :
    invalid_template_end src pos ⦃ r =>
      r.map (·.val) = invalidTemplateEnd (specSource src) pos.val ⦄ := by
  unfold invalid_template_end invalidTemplateEnd
  step as ⟨legacy, hl⟩
  rw [← hl]
  cases legacy with
  | some e => simp [string_escape.specLegacyEscape]
  | none =>
    step as ⟨hex, hx⟩
    rw [← hx]
    cases hex with
    | some start =>
      step as ⟨stop, hs⟩
      simp [hs]
    | none =>
      step as ⟨unicode, hu⟩
      cases unicode with
      | none => simp [← hu]
      | some start =>
        simp [← hu]
        step as ⟨brace, hb⟩
        rw [← hb]
        cases brace <;> step as ⟨stop, hs⟩ <;> simp [hs]

end seedbed_typescript.scanner.template
