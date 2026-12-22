import Spec.TypeScript.Full.Rules.Callable
import Spec.TypeScript.Full.Rules.TypePredicate

namespace Spec.TypeScript.Full

open Initial (opt tok)

def signatureDelimiter {r} (kind : TokenKind) : Body r Token :=
  .validate (fun _ t => if t.kind == kind then none else some t.span.start) (.peek .normal)

def callableTail {r} : Body r (Delimited × Node) :=
  let args : Body r Delimited := .map Prod.snd (.seq (signatureDelimiter .leftParen)
    (.within (.parameters .ordinary) (.ref .parameter_list)))
  let result : Body r Node := .map Prod.snd (.seq (signatureDelimiter .arrow) (.ref .signature_return))
  .seq args result

def constructorPart (label : Alternative .constructor_type)
    (modifier : Body .constructor_type (Option Token)) : Body .constructor_type Node :=
  .tag label (.mapWithContext (fun ctx (pos, m, kw, types, parameters, result) =>
    Node.constructorType ctx pos m kw types parameters result)
    (.seq .here (.seq modifier (.seq (typeKeyword .kwNew)
      (.cut (.seq (opt (.ref .type_parameters)) callableTail))))))

def abstractModifier : Body .constructor_type (Option Token) :=
  .map (fun (_, t) => some t) (.seq (.look (.seq (tok .kwAbstract) (tok .kwNew)))
    (typeKeyword .kwAbstract))

def constructorType : Body .constructor_type Node :=
  .choice (constructorPart ⟨"new", by decide⟩ (.map (fun _ => none) .here))
    (constructorPart ⟨"abstract", by decide⟩ abstractModifier)

end Spec.TypeScript.Full
