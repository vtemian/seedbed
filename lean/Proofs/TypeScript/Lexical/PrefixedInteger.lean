import Proofs.TypeScript.Lexical.IntegerPrefix
import Proofs.TypeScript.Lexical.RequiredDigits
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.number

@[step]
theorem scan_binary_integer_spec (src : Slice U8) (pos : Usize) :
    scan_binary_integer src pos ⦃ r =>
      specLex (Option.map digits.specRun) r =
        Spec.TypeScript.binaryInteger (specSource src) pos.val ⦄ := by
  unfold scan_binary_integer Spec.TypeScript.binaryInteger Spec.TypeScript.prefixedInteger
  step as ⟨hit, hp⟩
  rw [← hp]
  rcases hit with _ | ⟨radix, start⟩
  · simp [specLex]
  cases radix <;> simp [digits.specRadix, specLex]
  step as ⟨run, hr⟩
  simp only [digits.specRadix] at hr
  rw [← hr]
  cases run <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, Except.map]

@[step]
theorem scan_octal_integer_spec (src : Slice U8) (pos : Usize) :
    scan_octal_integer src pos ⦃ r =>
      specLex (Option.map digits.specRun) r =
        Spec.TypeScript.octalInteger (specSource src) pos.val ⦄ := by
  unfold scan_octal_integer Spec.TypeScript.octalInteger Spec.TypeScript.prefixedInteger
  step as ⟨hit, hp⟩
  rw [← hp]
  rcases hit with _ | ⟨radix, start⟩
  · simp [specLex]
  cases radix <;> simp [digits.specRadix, specLex]
  step as ⟨run, hr⟩
  simp only [digits.specRadix] at hr
  rw [← hr]
  cases run <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, Except.map]

@[step]
theorem scan_hex_integer_spec (src : Slice U8) (pos : Usize) :
    scan_hex_integer src pos ⦃ r =>
      specLex (Option.map digits.specRun) r =
        Spec.TypeScript.hexInteger (specSource src) pos.val ⦄ := by
  unfold scan_hex_integer Spec.TypeScript.hexInteger Spec.TypeScript.prefixedInteger
  step as ⟨hit, hp⟩
  rw [← hp]
  rcases hit with _ | ⟨radix, start⟩
  · simp [specLex]
  cases radix <;> simp [digits.specRadix, specLex]
  step as ⟨run, hr⟩
  simp only [digits.specRadix] at hr
  rw [← hr]
  cases run <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, Except.map]

end seedbed_typescript.scanner.number
