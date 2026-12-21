import Spec.TypeScript.Full.Operator
import Spec.TypeScript.Full.Rules.Keywords

namespace Spec.TypeScript.Full

def parenthesizedExpression : Body .primary_expression Node :=
  .tag ⟨"group", by decide⟩ (.mapWithContext (fun ctx (l, e, r) =>
    Node.group ctx ⟨l.span.start, r.span.stop⟩ e)
    (.seq (Initial.tok .leftParen) (.seq (.cut (.within .allowIn (.ref .expression)))
      (.cut (Initial.tok .rightParen)))))

def primaryAtom : Body .primary_expression Node :=
  .choice (.tag ⟨"literal", by decide⟩ (.ref .literal))
    (.choice (.tag ⟨"this", by decide⟩ (.ref .this_expression))
      (.choice (.tag ⟨"super", by decide⟩ (.ref .super_keyword))
        (.choice (.tag ⟨"private", by decide⟩ (.ref .private_name))
          (.tag ⟨"name", by decide⟩ (.ref .identifier_reference)))))

def metaStart {r} (label : Alternative r) (keyword : TokenKind) : Body r Node :=
  .tag label (.map Prod.snd (.seq (nextKind keyword) (.ref .meta_property)))

def primaryExpression : Body .primary_expression Node :=
  .choice parenthesizedExpression
    (.choice (.tag ⟨"array", by decide⟩ (.ref .array_literal))
      (.choice (.tag ⟨"object", by decide⟩ (.ref .object_literal))
        (.choice (.tag ⟨"template", by decide⟩ (.ref .template_expression))
          (.choice (metaStart ⟨"new_target", by decide⟩ .kwNew)
            (.choice (.tag ⟨"new", by decide⟩ (.ref .new_expression)) primaryAtom)))))

def propertyLiterals : List (Leaf .property_name) :=
  [numericLeaf ⟨"number", by decide⟩, bigintLeaf ⟨"bigint", by decide⟩,
   stringLeaf ⟨"string", by decide⟩]

theorem propertyLiterals_tokens :
    propertyLiterals.map Leaf.token = [.numericLiteral, .bigIntLiteral, .stringLiteral] := rfl

def propertyName : Body .property_name Node :=
  leafChoices propertyLiterals
    (.choice (.tag ⟨"computed", by decide⟩ (.ref .computed_name))
      (.choice (.tag ⟨"private", by decide⟩ (.ref .private_name))
        (.tag ⟨"name", by decide⟩ (.ref .property_identifier))))

end Spec.TypeScript.Full
