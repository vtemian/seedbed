import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Full.Rules.Signature
import Spec.TypeScript.Full.Rules.TypeArguments

namespace Spec.TypeScript.Full

open Initial (opt tok)

def modifierToken {r} : Body r Token :=
  .guard (fun _ t => (staticModifier :: modifierKeywords).any (fun leaf => leaf.token == t.kind))
    (.name .normal .property)

def indexAhead : Body .index_signature Unit :=
  let delimiter : Body .index_signature Token := .choice (tok .colon) (tok .comma)
  let ending : Body .index_signature Token := .choice delimiter
    (.map Prod.snd (.seq (tok .question) (.choice delimiter (tok .rightBracket))))
  let named : Body .index_signature Token := .map Prod.snd
    (.seq (.choice modifierToken referenceToken) ending)
  let modified : Body .index_signature Token := .map Prod.snd (.seq modifierToken referenceToken)
  .look (.seq (tok .leftBracket)
    (.choice (tok .ellipsis) (.choice (tok .rightBracket) (.choice modified named))))

def indexParameters : Body .index_parameters Delimited :=
  .tag ⟨"brackets", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (tok .leftBracket) (.within .indexParameters (.commaItems (.ref .parameter) true true))
      (typeClose .rightBracket (requiredRight .rightBracket))))

def Node.indexSignature (ctx : Initial.Context) (params : Delimited) (ty : Option Node) (stop : Nat) :
    Node :=
  .inContext ctx ⟨params.span.start, stop⟩ .indexSignature
    (.optionalMany none (.many params.items (.optional ty (.derived .nil))))

def indexSignature : Body .index_signature Node :=
  .tag ⟨"brackets", by decide⟩ (.mapWithContext (fun ctx (_, params, ty, stop) =>
    Node.indexSignature ctx params ty stop)
    (.seq indexAhead (.cut (.seq (.ref .index_parameters) (.seq (opt (.ref .annotation)) memberStop)))))

end Spec.TypeScript.Full
