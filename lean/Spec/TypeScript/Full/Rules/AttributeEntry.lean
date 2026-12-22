import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (tok)

def attributeString : Body .attribute_entry Node :=
  .mapWithContext (fun ctx t => Node.inContext ctx t.span .stringLiteral (stringFields t))
    (tok .stringLiteral)

def attributePair (label : Alternative .attribute_entry) (name : Body .attribute_entry Node) :
    Body .attribute_entry Node :=
  .tag label (.mapWithContext (fun ctx (key, _, value) =>
    Node.inContext ctx ⟨key.span.start, value.span.stop⟩ .importAttribute
      (.child key (.child value .nil)))
    (.seq name (.cut (.seq (requiredRight .colon)
      (.within .freshAssignment (.choice (.ref .assignment_expression) missingExpression))))))

def attributeEntry : Body .attribute_entry Node :=
  .choice (attributePair ⟨"name", by decide⟩ (.ref .identifier_or_keyword))
    (attributePair ⟨"string", by decide⟩ attributeString)

end Spec.TypeScript.Full
