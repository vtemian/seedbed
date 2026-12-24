import Proofs.TypeScript.Lexical.Decimal
import Proofs.TypeScript.Lexical.Exponent
import Spec.TypeScript.Lexical.DecimalBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.decimal

def specBody (body : DecimalBody) : Spec.TypeScript.DecimalBody :=
  ⟨body.stop.val, body.separated, body.fraction, body.exponent.map specSign⟩

@[step]
theorem with_exponent_spec (src : Slice U8) (part : digits.DigitRun) (dot : Bool) :
    with_exponent src part dot ⦃ r =>
      specLex specBody r = Spec.TypeScript.withExponent (specSource src) (digits.specRun part) dot ⦄ := by
  unfold with_exponent Spec.TypeScript.withExponent
  step as ⟨e, he⟩
  rcases e with (_ | _) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specBody, specExponent, digits.specRun, ← he]
  split <;> simp_all [specLex]

@[step]
theorem decimal_tail_spec (src : Slice U8) (whole : digits.DigitRun) :
    decimal_tail src whole ⦃ r =>
      specLex specBody r = Spec.TypeScript.decimalTail (specSource src) (digits.specRun whole) ⦄ := by
  unfold decimal_tail Spec.TypeScript.decimalTail
  step as ⟨f, hf⟩
  rcases f with (_ | frac) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, digits.specRun, ← hf]
  · exact with_exponent_spec src whole false
  · cases whole.separated <;> simp <;> step <;> assumption

end seedbed_typescript.scanner.decimal
