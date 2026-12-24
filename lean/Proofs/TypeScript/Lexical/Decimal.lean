import Proofs.TypeScript.Lexical.Digits
import Proofs.TypeScript.Lexical.Literal
import Spec.TypeScript.Lexical.Decimal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.decimal

@[step]
theorem scan_decimal_integer_spec (src : Slice U8) (pos : Usize) :
    scan_decimal_integer src pos ⦃ r =>
      specLex (Option.map digits.specRun) r =
        Spec.TypeScript.decimalInteger (specSource src) pos.val ⦄ := by
  unfold scan_decimal_integer Spec.TypeScript.decimalInteger
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | none => simp [specLex]
  | some first =>
    simp [specByteStep, u8_eq_iff]
    split
    · step as ⟨mark, hm⟩
      cases mark <;> simp [← hm, specLex, specLexError, digits.specRun]
    · step as ⟨yes, hy⟩
      simp only [digits.specRadix] at hy
      rw [← hy]
      split
      · exact digits.scan_digits_spec src pos .Decimal
      · simp [specLex]

@[step]
theorem scan_fraction_spec (src : Slice U8) (pos : Usize) :
    scan_fraction src pos ⦃ r =>
      specLex (Option.map digits.specRun) r =
        Spec.TypeScript.fraction (specSource src) pos.val ⦄ := by
  unfold scan_fraction Spec.TypeScript.fraction
  step as ⟨dot, hd⟩
  cases dot with
  | none => simp [← hd, specLex]
  | some start =>
    simp [← hd]
    step as ⟨run, hr⟩
    simp only [digits.specRadix] at hr
    rw [← hr]
    rcases run with (_ | _) | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, digits.specRun]

end seedbed_typescript.scanner.decimal
