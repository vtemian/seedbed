import Spec.TypeScript.Lexical.IdentifierName

namespace Spec.TypeScript

def numericBoundary (src : Source) (pos stop : Nat) (scientific : Bool) : Option Diagnostic :=
  match readByte src stop with
  | none => none
  | some first =>
    if first.value = 92 then none
    else
      match identifierName src stop with
      | .error d => some d
      | .ok none => none
      | .ok (some name) =>
        if first.value = 110 ∧ name.span.stop = first.next then
          some ⟨if scientific then .bigintExponent else .bigintFraction, pos⟩
        else some ⟨.identifierAfterNumber, stop⟩

variable {src : Source} {pos stop : Nat} {scientific : Bool} {b : Nat}

theorem numericBoundary_none_iff :
    numericBoundary src pos stop scientific = none ↔
      src[stop]? = none ∨ src[stop]? = some 92 ∨ identifierName src stop = .ok none := by
  unfold numericBoundary readByte
  cases src[stop]? with
  | none => simp
  | some first =>
    by_cases h : first = 92
    · simp [h]
    simp [h]
    split <;> simp_all
    split <;> simp

theorem numericBoundary_identifier {name : IdentifierName}
    (hb : src[stop]? = some b) (hne : b ≠ 92)
    (hn : identifierName src stop = .ok (some name)) :
    numericBoundary src pos stop scientific = some
      (if b = 110 ∧ name.span.stop = stop + 1 then
        ⟨if scientific then .bigintExponent else .bigintFraction, pos⟩
       else ⟨.identifierAfterNumber, stop⟩) := by
  simp [numericBoundary, readByte, hb, hne, hn, apply_ite some]

theorem numericBoundary_error {d : Diagnostic}
    (hb : src[stop]? = some b) (hne : b ≠ 92) (he : identifierName src stop = .error d) :
    numericBoundary src pos stop scientific = some d := by
  simp [numericBoundary, readByte, hb, hne, he]

end Spec.TypeScript
