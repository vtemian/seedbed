import Proofs.TypeScript.Lexical.Radix
import Proofs.TypeScript.Lexical.Line
import Spec.TypeScript.Lexical.PrefixedInteger
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.number

@[step]
theorem integer_prefix_spec (src : Slice U8) (pos : Usize) :
    integer_prefix src pos ⦃ r =>
      r.map (fun p => (digits.specRadix p.1, p.2.val)) =
        Spec.TypeScript.integerPrefix (specSource src) pos.val ⦄ := by
  unfold integer_prefix Spec.TypeScript.integerPrefix
  step as ⟨x, hx⟩
  rw [← hx]
  cases x with
  | none => simp
  | some first =>
    simp [specByteStep, u8_eq_iff]
    split
    · step as ⟨y, hy⟩
      rw [← hy]
      cases y with
      | none => simp
      | some marker =>
        simp [specByteStep, specSource]
        split
        · simp_all
        next h =>
          simp only [Nat.lt_of_not_ge h, ite_true]
          split <;> simp_all [u8_eq_iff, Spec.TypeScript.radixMarker, digits.specRadix]
          all_goals try rfl
          split <;> first | rfl | contradiction
    · simp

end seedbed_typescript.scanner.number
