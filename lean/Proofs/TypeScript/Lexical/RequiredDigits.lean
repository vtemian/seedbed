import Proofs.TypeScript.Lexical.Digits
import Spec.TypeScript.Lexical.RequiredDigits
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.number

@[step]
theorem missing_digit_spec (radix : digits.Radix) (pos : Usize) :
    missing_digit radix pos ⦃ r =>
      specLexError r = ⟨(digits.specRadix radix).expected, pos.val⟩ ⦄ := by
  cases radix <;> simp [missing_digit, specLexError, digits.specRadix, Spec.TypeScript.Radix.expected]

@[step]
theorem required_digits_spec (src : Slice U8) (pos : Usize) (radix : digits.Radix) :
    required_digits src pos radix ⦃ r =>
      specLex digits.specRun r =
        Spec.TypeScript.requiredDigits (specSource src) pos.val (digits.specRadix radix) ⦄ := by
  unfold required_digits Spec.TypeScript.requiredDigits
  step as ⟨entry, h⟩
  rw [← h]
  cases entry with
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  | Ok opt =>
    cases opt
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specLex, Option.map_none]
      step as ⟨err, he⟩
      simp [he]
    · simp [core.result.Result.Insts.CoreOpsTry.branch, specLex]

end seedbed_typescript.scanner.number
