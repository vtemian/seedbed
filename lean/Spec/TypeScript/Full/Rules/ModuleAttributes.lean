import Spec.TypeScript.Full.Rules.ImportAttributes
import Spec.TypeScript.Full.Rules.Signature
import Spec.TypeScript.Full.Rules.Specifier

namespace Spec.TypeScript.Full

open Initial (opt tok)

def moduleIdentifier {r} : Body r Node :=
  .map Prod.snd (.seq (.validate (fun ctx t =>
    if typeParameterName ctx t || t.kind == .eof then none else some t.span.start)
    (.peek .normal)) (.cut (.ref .identifier_reference)))

def moduleKeyword {r} (kind : TokenKind) : Body r Token :=
  .map Prod.snd (.seq (signatureDelimiter kind) (typeKeyword kind))

def moduleSpecifier : Body .module_specifier Node :=
  let quoted : Leaf .module_specifier := stringLeaf ⟨"string", by decide⟩
  .choice (quoted.form .normal)
    (.tag ⟨"expression", by decide⟩ (.ref .expression))

def moduleAttributeList {r} (label : Alternative r) (keyword : TokenKind)
    (allowed : keyword ∈ [TokenKind.kwWith, .kwAssert]) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (kw, e) =>
    Node.inContext ctx ⟨kw.span.start, e.span.stop⟩ .importAttributes
      (.token keyword allowed (.many e.value.2 (.flag e.value.1.precedingLineBreak .nil))))
    (.seq (typeKeyword keyword) (.cut attributeBlock)))

def assertClause : Body .assert_clause Node :=
  moduleAttributeList ⟨"assert", by decide⟩ .kwAssert (by decide)

def moduleAttributes : Body .module_attributes Node :=
  .choice (moduleAttributeList ⟨"with", by decide⟩ .kwWith (by decide))
    (.tag ⟨"assert", by decide⟩ (.ref .assert_clause))

def attachedAttributes {r} (isImport : Bool) : Body r Node :=
  .map Prod.snd (.seq (.guard (fun _ t =>
    !t.precedingLineBreak || (isImport && t.kind == .kwWith)) (.peek .normal))
    (.ref .module_attributes))

def moduleFrom {r} : Body r Node :=
  .map Prod.snd (.seq (moduleKeyword .kwFrom) (.cut (.choice (.ref .module_specifier) missingExpression)))

end Spec.TypeScript.Full
