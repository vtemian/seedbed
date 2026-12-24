import Proofs.TypeScript.Lexical.Character
import Proofs.TypeScript.Lexical.StartPart
import Spec.TypeScript.Lexical.IdentifierUnit

namespace Spec.TypeScript

theorem identifierUnit_progress {accept : Nat → Bool} {src : Source} {pos : Nat} {u : IdentifierUnit}
    (h : identifierUnit accept src pos = .ok (some u)) : pos < u.next ∧ u.next ≤ src.length := by
  obtain ⟨_, hs⟩ := identifierUnit_some.mp h
  split at hs
  · exact sourceCharacter_progress hs.2
  · obtain ⟨lo, hi, _⟩ := unicodeEscape_bounds hs
    exact ⟨lo, hi⟩

theorem identifierPart_of_start {src : Source} {pos : Nat} {u : IdentifierUnit}
    (h : identifierStart src pos = .ok (some u)) : identifierPart src pos = .ok (some u) := by
  obtain ⟨ha, hs⟩ := identifierUnit_some.mp h
  exact identifierUnit_some.mpr ⟨identifierPartCode_of_start ha, hs⟩

end Spec.TypeScript
