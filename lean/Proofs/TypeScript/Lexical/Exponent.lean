import Proofs.TypeScript.Lexical.RequiredDigits
import Spec.TypeScript.Lexical.Decimal
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.decimal

def specSign : ExponentSign → Spec.TypeScript.ExponentSign
  | .Unsigned => .unsigned
  | .Plus => .plus
  | .Minus => .minus

def specExponent (e : Exponent) : Spec.TypeScript.Exponent :=
  ⟨e.stop.val, e.separated, specSign e.sign⟩

@[step]
theorem exponent_sign_spec (src : Slice U8) (pos : Usize) :
    exponent_sign src pos ⦃ r =>
      (specSign r.1, r.2.val) = Spec.TypeScript.exponentSign (specSource src) pos.val ⦄ := by
  unfold exponent_sign Spec.TypeScript.exponentSign
  step as ⟨x, hx⟩
  rw [← hx]
  cases x with
  | none => simp [specSign]
  | some s =>
    simp [specByteStep, u8_eq_iff]
    split_ifs <;> simp [specSign]

@[step]
theorem scan_exponent_spec (src : Slice U8) (pos : Usize) :
    scan_exponent src pos ⦃ r =>
      specLex (Option.map specExponent) r = Spec.TypeScript.exponent (specSource src) pos.val ⦄ := by
  unfold scan_exponent Spec.TypeScript.exponent
  step as ⟨x, hx⟩
  rw [← hx]
  cases x with
  | none => simp [specLex]
  | some first =>
    simp only [Option.map_some, specByteStep]
    split <;> simp_all [u8_eq_iff, specLex]
    case h_3 => rintro (h | h) <;> contradiction
    case h_1 | h_2 =>
      rw [ite_eq_left (by decide)]
      step as ⟨sign, start, hs⟩
      rw [← hs]
      step as ⟨run, hr⟩
      simp only [digits.specRadix] at hr
      rw [← hr]
      cases run <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, specExponent, digits.specRun]

end seedbed_typescript.scanner.decimal
