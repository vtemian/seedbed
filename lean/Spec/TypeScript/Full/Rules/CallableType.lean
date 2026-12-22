import Spec.TypeScript.Full.Rules.Callable
import Spec.TypeScript.Full.Rules.TypePredicate
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial (opt tok)

def signatureDelimiter {r} (kind : TokenKind) : Body r Token :=
  .validate (fun _ t => if t.kind == kind then none else some t.span.start) (.peek .normal)

def missingParameters {r} : Body r Delimited :=
  let probe : Body r Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let absent : Body r Token := .guard (fun _ t => t.kind != .leftParen) (.peek .normal)
  .map (fun (_, p, _) => ⟨⟨p, p⟩, ⟨⟨p, p⟩, [], false⟩⟩) (.seq probe (.seq .here absent))

def callableTarget {r} : Body r Node :=
  .map Prod.snd (.seq (opt (tok .arrow))
    (.within .signatureReturn (.choice (missingTypeAt typeOperandEnd) (.ref .type_or_predicate))))

def probeCallableResult {r} : Body r Node :=
  let probe : Body r Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  .map Prod.snd (.seq probe (.cut callableTarget))

def callableTail {r} (afterPrefix : Bool) : Body r (Delimited × Node) :=
  let args : Body r Delimited := .map Prod.snd (.seq (signatureDelimiter .leftParen)
    (.within (.parameters .ordinary) (.ref .parameter_list)))
  let result : Body r Node := .map Prod.snd (.seq (signatureDelimiter .arrow) (.ref .signature_return))
  .seq (if afterPrefix then .choice missingParameters args else args) (.choice probeCallableResult result)

def constructorPart (label : Alternative .constructor_type)
    (modifier : Body .constructor_type (Option Token)) : Body .constructor_type Node :=
  .tag label (.mapWithContext (fun ctx (pos, m, kw, types, parameters, result) =>
    Node.constructorType ctx pos m kw types parameters result)
    (.seq .here (.seq modifier (.seq (typeKeyword .kwNew)
      (.cut (.seq (opt (.ref .type_parameters)) (callableTail true)))))))

def abstractModifier : Body .constructor_type (Option Token) :=
  .map (fun (_, t) => some t) (.seq (.look (.seq (tok .kwAbstract) (tok .kwNew)))
    (typeKeyword .kwAbstract))

def constructorType : Body .constructor_type Node :=
  .choice (constructorPart ⟨"new", by decide⟩ (.map (fun _ => none) .here))
    (constructorPart ⟨"abstract", by decide⟩ abstractModifier)

def completeParameterName (ctx : Initial.Context) (name : Node) : Bool :=
  !ctx.flags.typeProbe || name.preorder.all fun n =>
    n.kind != .identifier || n.span.start != n.span.stop

def functionParameterName : Body .function_type Unit :=
  .choice (.map (fun _ => ()) (tok .kwThis))
    (.map (fun _ => ()) (.guard completeParameterName (.ref .binding_name)))

def functionParameterSuffix : Body .function_type Token :=
  let suffix : Body .function_type Token := .guard (fun _ t =>
    t.kind == .colon || t.kind == .comma || t.kind == .question || t.kind == .equal) (.peek .normal)
  let arrow : Body .function_type Token := .map Prod.snd (.seq (tok .rightParen) (tok .arrow))
  .choice suffix arrow

def functionParameterStart : Body .function_type Token :=
  let immediate : Body .function_type Token := .guard (fun _ t =>
    t.kind == .rightParen || t.kind == .ellipsis) (.peek .normal)
  let skipped : Body .function_type (Option (Initial.Items Node)) :=
    opt (.within .typeProbe (.ref .modifier_list))
  .choice immediate (.map (fun (_, _, t) => t)
    (.seq skipped (.seq functionParameterName functionParameterSuffix)))

def functionTypeAhead : Body .function_type Unit :=
  .look (.seq (tok .leftParen) functionParameterStart)

def genericFunctionType : Body .function_type Node :=
  .tag ⟨"generic", by decide⟩ (.mapWithContext (fun ctx (types, parameters, result) =>
    Node.functionType ctx (some types) parameters result)
    (.seq (.ref .type_parameters) (.cut (callableTail true))))

def parenthesizedFunctionType : Body .function_type Node :=
  .tag ⟨"parenthesized", by decide⟩ (.mapWithContext (fun ctx (_, parameters, result) =>
    Node.functionType ctx none parameters result)
    (.seq functionTypeAhead (.cut (callableTail false))))

def functionType : Body .function_type Node :=
  .choice genericFunctionType parenthesizedFunctionType

end Spec.TypeScript.Full
