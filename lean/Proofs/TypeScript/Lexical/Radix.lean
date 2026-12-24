import Proofs.TypeScript.Lexical.Hex
import Spec.TypeScript.Lexical.Digits
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.digits

def specRadix : Radix → Spec.TypeScript.Radix
  | .Binary => .binary
  | .Octal => .octal
  | .Decimal => .decimal
  | .Hex => .hex

def specRun (r : DigitRun) : Spec.TypeScript.DigitRun := ⟨r.stop.val, r.separated⟩

@[step]
theorem Radix.accepts_spec (radix : Radix) (byte : U8) :
    radix.accepts byte ⦃ r => r = (specRadix radix).accepts byte.val ⦄ := by
  unfold Radix.accepts Spec.TypeScript.Radix.accepts
  step as ⟨digit, hd⟩
  rw [← hd]
  cases digit with
  | none => simp
  | some value =>
    cases radix <;> simp [specRadix, Spec.TypeScript.Radix.base] <;> rfl

end seedbed_typescript.scanner.digits
