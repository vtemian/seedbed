import Proofs.TypeScript.Lexical.DecimalBody
import Proofs.TypeScript.Lexical.IntegerPrefix
import Proofs.TypeScript.Lexical.NumericBoundary
import Spec.TypeScript.Lexical.NumericLiteral
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.number

open Spec.TypeScript

def specNumber (n : NumericLiteral) : Spec.TypeScript.NumericLiteral :=
  ⟨n.stop.val, digits.specRadix n.radix, n.separated, n.fraction, n.exponent.map decimal.specSign, n.bigint⟩

@[step]
theorem bigint_suffix_spec (src : Slice U8) (pos : Usize) :
    bigint_suffix src pos ⦃ r => (r.1.val, r.2) = bigintSuffix (specSource src) pos.val ⦄ := by
  unfold bigint_suffix bigintSuffix
  step as ⟨hit, hh⟩
  cases hit <;> simp [← hh]

@[step]
theorem prefixed_number_spec (src : Slice U8) (radix : digits.Radix) (run : digits.DigitRun) :
    prefixed_number src radix run ⦃ r =>
      specNumber r = prefixedNumber (specSource src) (digits.specRadix radix) (digits.specRun run) ⦄ := by
  unfold prefixed_number prefixedNumber
  step as ⟨stop, big, hs⟩
  simp [digits.specRun, specNumber, ← hs]

@[step]
theorem decimal_number_spec (src : Slice U8) (body : decimal.DecimalBody) :
    decimal_number src body ⦃ r =>
      specNumber r = decimalNumber (specSource src) (decimal.specBody body) ⦄ := by
  unfold decimal_number decimalNumber
  rcases body with ⟨_, _, _ | _, _ | _⟩ <;>
    simp [decimal.specBody, core.option.Option.is_some, specNumber, digits.specRadix]
  step as ⟨stop, big, hs⟩
  simp [← hs]

@[step]
theorem scan_numeric_literal_spec (src : Slice U8) (pos : Usize) :
    scan_numeric_literal src pos ⦃ r =>
      specLex (Option.map specNumber) r = numericLiteral (specSource src) pos.val ⦄ := by
  unfold scan_numeric_literal numericLiteral
  step as ⟨hit, hh⟩
  rw [← hh]
  rcases hit with _ | ⟨radix, start⟩
  · step as ⟨r, hr⟩
    rw [← hr]
    rcases r with (_ | body) | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
    have hs : (if body.fraction then ok false else ok body.exponent.isSome) =
        ok (!(decimal.specBody body).fraction && (decimal.specBody body).exponent.isSome) := by
      rcases body with ⟨_, _, _ | _, _ | _⟩ <;> rfl
    rw [hs, Std.bind_ok]
    step as ⟨n, hn⟩
    rw [← hn]
    step as ⟨diag, hd⟩
    cases diag <;> simp [specNumber, ← hd]
  · simp only [Option.map_some]
    step as ⟨run, hr⟩
    rw [← hr]
    cases run <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
    step as ⟨n, hn⟩
    simp [hn]

@[step]
theorem scan_bigint_spec (src : Slice U8) (pos : Usize) :
    scan_bigint src pos ⦃ r =>
      specLex (Option.map specNumber) r = bigint (specSource src) pos.val ⦄ := by
  unfold scan_bigint bigint
  step as ⟨r, hr⟩
  rw [← hr]
  rcases r with (_ | n) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, specNumber]
  split <;> simp [specNumber]

end seedbed_typescript.scanner.number
