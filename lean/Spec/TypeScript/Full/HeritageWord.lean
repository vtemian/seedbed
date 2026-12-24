import Spec.TypeScript.Full.Rules.Heritage

namespace Spec.TypeScript.Full

def heritageWord (isExtends : Bool) : TokenKind :=
  if isExtends then .kwExtends else .kwImplements

theorem heritageWord_mem (isExtends : Bool) :
    heritageWord isExtends ∈ [TokenKind.kwExtends, .kwImplements] := by
  cases isExtends <;> decide

end Spec.TypeScript.Full
