import Proofs.TypeScript.Lexical.Digits
import Proofs.TypeScript.Lexical.Literal
import Spec.TypeScript.Lexical.LegacyEscape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string_escape

open Spec.TypeScript

def specLegacyEscape (e : LegacyEscape) : Spec.TypeScript.LegacyEscape :=
  let kind := match e.kind with
    | .Octal => Spec.TypeScript.LegacyEscapeKind.octal
    | .NonOctalDecimal => Spec.TypeScript.LegacyEscapeKind.nonOctalDecimal
  ⟨kind, e.next.val⟩

@[step]
theorem plain_zero_spec (src : Slice U8) (first : source.ByteStep) :
    plain_zero src first ⦃ r => r = decide (first.value.val = 48 ∧
      (specSource src)[first.next.val]?.any Radix.decimal.accepts = false) ⦄ := by
  unfold plain_zero
  simp [u8_eq_iff]
  split
  next h =>
    step as ⟨x, hx⟩
    rw [← List.head?_drop]
    cases x with
    | none => simp [digits.read_empty hx.symm, h]
    | some s =>
      have hs : readByte (specSource src) first.next.val = some (specByteStep s) := hx.symm
      rw [(digits.read_step hs).1]
      step as ⟨b, hb⟩
      simp only [digits.specRadix] at hb
      simp [hb, h]
  next h => simp [h]

@[step]
theorem octal_step_spec (src : Slice U8) (pos : Usize) :
    octal_step src pos ⦃ r => r.val = octalStep (specSource src) pos.val ⦄ := by
  unfold octal_step octalStep
  step as ⟨x, hx⟩
  rw [← hx]
  cases x with
  | none => simp
  | some s =>
    step as ⟨b, hb⟩
    simp only [digits.specRadix] at hb
    simp [specByteStep, ← hb]
    split <;> simp

@[step]
theorem scan_legacy_escape_spec (src : Slice U8) (pos : Usize) :
    scan_legacy_escape src pos ⦃ r =>
      r.map specLegacyEscape = legacyEscape (specSource src) pos.val ⦄ := by
  unfold scan_legacy_escape legacyEscape
  step as ⟨start, hs⟩
  cases start with
  | none => simp [← hs]
  | some start =>
    simp [← hs]
    step as ⟨first, hf⟩
    rw [← hf]
    cases first with
    | none => simp
    | some f =>
      step as ⟨zero, hz⟩
      simp only [Option.map_some, Option.bind_some, specByteStep, hz, decide_eq_true_eq]
      split
      · simp
      · step as ⟨oct, ho⟩
        simp only [digits.specRadix] at ho
        rw [← ho]
        split
        · step as ⟨second, he⟩
          rw [← he]
          split
          · split
            · step as ⟨last, hl⟩
              simp [specLegacyEscape, hl]
              scalar_tac
            · simp [specLegacyEscape]
              scalar_tac
          · simp [specLegacyEscape]
            scalar_tac
        · step as ⟨dec, hd⟩
          simp only [digits.specRadix] at hd
          rw [← hd]
          split <;> simp [specLegacyEscape]

end seedbed_typescript.scanner.string_escape
