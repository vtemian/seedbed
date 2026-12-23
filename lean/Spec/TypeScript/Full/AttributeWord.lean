import Spec.TypeScript.Full.Rules.ImportAttributes

namespace Spec.TypeScript.Full

def attributeWord (assertion : Bool) : TokenKind :=
  if assertion then .kwAssert else .kwWith

theorem attributeWord_mem (assertion : Bool) :
    attributeWord assertion ∈ [TokenKind.kwWith, .kwAssert] := by
  cases assertion <;> decide

end Spec.TypeScript.Full
