import Proofs.TypeScript.Source
import Spec.TypeScript.Lexical.StringUnit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

def specUnits : Utf16Units → List Nat
  | .Empty => []
  | .Single value => [value.val]
  | .Pair high low => [high.val, low.val]

@[step]
theorem utf16_spec (value : U32) :
    utf16 value ⦃ r => specUnits r = Spec.TypeScript.utf16 value.val ⦄ := by
  unfold utf16 Spec.TypeScript.utf16
  split
  · rw [ite_eq_left (show value.val < 65536 by scalar_tac)]
    simp [specUnits]
  rw [ite_eq_right (show ¬ value.val < 65536 by scalar_tac)]
  step as ⟨offset, ho⟩
  step as ⟨quotient, hq⟩
  step as ⟨high, hh⟩
  step as ⟨remainder, hr⟩
  step as ⟨low, hl⟩
  simp [specUnits, hh, hl, hq, hr, ho]

end seedbed_typescript.scanner.string
