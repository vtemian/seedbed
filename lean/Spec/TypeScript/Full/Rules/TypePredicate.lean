import Spec.TypeScript.Full.Rules.ConditionalType

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Node.predicate (ctx : Initial.Context) (modifier : Option Node) (subject : Node)
    (target : Option Node) : Node :=
  let span : Span := ⟨(modifier.getD subject).span.start, (target.getD subject).span.stop⟩
  Node.inContext ctx span .typePredicate (.optional modifier (.child subject (.optional target .nil)))

def predicateIs {r} : Body r Token :=
  .map Prod.snd (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) (typeKeyword .kwIs))

def predicateTarget {r} : Body r Node :=
  .choice (missingTypeAt typeOperandEnd) (.ref .type)

def predicatePart (label : Alternative .type_predicate) (subject : Body .type_predicate Node) :
    Body .type_predicate Node :=
  .tag label (.mapWithContext (fun ctx (n, _, target) =>
    Node.predicate ctx none n (some target))
    (.seq subject (.seq predicateIs (.cut predicateTarget))))

def thisPredicate : Body .type_predicate Node :=
  predicatePart ⟨"this", by decide⟩ (.ref .this_type)

def namedPredicate : Body .type_predicate Node :=
  predicatePart ⟨"name", by decide⟩ (.ref .identifier_reference)

def typePredicate : Body .type_predicate Node :=
  .choice thisPredicate namedPredicate

def predicateAhead : Body .type_or_predicate Unit :=
  .look (.seq referenceToken (.guard (fun _ t => !t.precedingLineBreak) (tok .kwIs)))

def typeOrPredicate : Body .type_or_predicate Node :=
  .choice (.tag ⟨"predicate", by decide⟩ (.map Prod.snd
      (.seq predicateAhead (.cut (.ref .type_predicate)))))
    (.tag ⟨"type", by decide⟩ (.ref .type))

def returnPart (label : Alternative .signature_return) (delimiter : TokenKind) :
    Body .signature_return Node :=
  .tag label (.map Prod.snd
    (.seq (tok delimiter) (.cut (.within .signatureReturn (.ref .type_or_predicate)))))

def signatureReturn : Body .signature_return Node :=
  .choice (returnPart ⟨"arrow", by decide⟩ .arrow) (returnPart ⟨"colon", by decide⟩ .colon)

def returnAfter {r} (delimiter : TokenKind) : Body r Node :=
  .map Prod.snd (.seq (nextKind delimiter) (.ref .signature_return))

def assertsAhead {r} : Body r Unit :=
  .look (.seq (tok .kwAsserts) (.guard (fun _ t =>
    !t.precedingLineBreak && propertyWord t) (.peek .normal)))

def assertsName : Body .asserts_predicate Node :=
  let lead : Body .asserts_predicate Token := .validate (fun ctx t =>
    if (Initial.NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind) ||
        (ctx.flags.typeProbe && t.kind == .privateIdentifier) then none else some t.span.start)
    (.peek .normal)
  .map Prod.snd (.seq lead (.choice (.ref .identifier_reference) (.ref .private_name)))

def assertionHead (label : Alternative .asserts_predicate) (subject : Body .asserts_predicate Node) :
    Body .asserts_predicate (Token × Node) :=
  .tag label (.map Prod.snd (.seq assertsAhead (.seq (typeKeyword .kwAsserts) subject)))

def assertionType : Body .asserts_predicate Node :=
  .tag ⟨"is", by decide⟩ (.map Prod.snd (.seq (typeKeyword .kwIs) (.cut predicateTarget)))

def assertsPredicate : Body .asserts_predicate Node :=
  let head := Initial.Form.choice (assertionHead ⟨"this", by decide⟩ (.ref .this_type))
    (assertionHead ⟨"name", by decide⟩ assertsName)
  .mapWithContext (fun ctx ((t, n), target) =>
    let modifier := Node.inContext ctx t.span .assertsKeyword .nil
    Node.predicate ctx (some modifier) n target)
    (.seq head (opt assertionType))

end Spec.TypeScript.Full
