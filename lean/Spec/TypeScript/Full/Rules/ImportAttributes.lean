import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (Enclosed Items opt tok)

def attributeBlock : Body .import_attributes (Enclosed (Token × Items Node)) :=
  .delimited (requiredRight .leftBrace)
    (.seq (.peek .normal) (.commaItems (.ref .attribute_entry) true true))
    (typeClose .rightBrace (requiredRight .rightBrace))

def attributeClause (label : Alternative .import_attributes) (keyword : TokenKind)
    (allowed : keyword ∈ [TokenKind.kwWith, .kwAssert]) : Body .import_attributes Node :=
  .tag label (.mapWithContext (fun ctx (_, _, e) =>
    Node.inContext ctx e.span .importAttributes
      (.token keyword allowed (.many e.value.2 (.flag e.value.1.precedingLineBreak .nil))))
    (.seq (typeKeyword keyword) (.cut (.seq (requiredRight .colon) attributeBlock))))

def importAttributes : Body .import_attributes Node :=
  .choice (attributeClause ⟨"with_colon", by decide⟩ .kwWith (by decide))
    (attributeClause ⟨"assert_colon", by decide⟩ .kwAssert (by decide))

def attributeOptions : Body .import_type_attributes Node :=
  .map (fun (_, attrs, _) => attrs)
    (.seq (.validate (fun _ t =>
       if t.kind == .kwWith || t.kind == .kwAssert then none else some t.span.start) (.peek .normal))
      (.seq (.ref .import_attributes) (opt (tok .comma))))

def importTypeAttributes : Body .import_type_attributes Node :=
  .tag ⟨"options", by decide⟩ (.map (fun (_, e) => e.value)
    (.seq (tok .comma) (.cut (.delimited (requiredRight .leftBrace)
      attributeOptions (typeClose .rightBrace (requiredRight .rightBrace))))))

end Spec.TypeScript.Full
