import Spec.TypeScript.Full.Rules.Keywords

namespace Spec.TypeScript.Full

def primaryExpression : Body .primary_expression Node :=
  .choice (.tag ⟨"literal", by decide⟩ (.ref .literal))
    (.choice (.tag ⟨"this", by decide⟩ (.ref .this_expression))
      (.choice (.tag ⟨"super", by decide⟩ (.ref .super_keyword))
        (.choice (.tag ⟨"private", by decide⟩ (.ref .private_name))
          (.tag ⟨"name", by decide⟩ (.ref .identifier_reference)))))

def propertyLiterals : List (Leaf .property_name) :=
  [numericLeaf ⟨"number", by decide⟩, bigintLeaf ⟨"bigint", by decide⟩,
   stringLeaf ⟨"string", by decide⟩]

theorem propertyLiterals_tokens :
    propertyLiterals.map Leaf.token = [.numericLiteral, .bigIntLiteral, .stringLiteral] := rfl

def propertyName : Body .property_name Node :=
  leafChoices propertyLiterals
    (.choice (.tag ⟨"private", by decide⟩ (.ref .private_name))
      (.tag ⟨"name", by decide⟩ (.ref .property_identifier)))

end Spec.TypeScript.Full
