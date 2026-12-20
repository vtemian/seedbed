import Proofs.TypeScript.Lexical.Token
import Proofs.TypeScript.Lexical.Predicates
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

@[step]
theorem match_byte_spec (src : Slice U8) (pos : Usize) (byte : U8) :
    match_byte src pos byte ⦃ r =>
      r.map (·.val) = matchBytes (specSource src) pos.val [byte.val] ⦄ := by
  unfold match_byte
  step as ⟨x, hx⟩
  rw [matchBytes, ← hx]
  cases x <;> simp [specByteStep, u8_eq_iff, matchBytes]
  split <;> simp

end seedbed_typescript.scanner
