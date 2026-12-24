import Spec.TypeScript.Full.Rules.CallableType

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Node.signature (ctx : Initial.Context) (keyword : Option Token) (types : Option Delimited)
    (parameters : Delimited) (result : Option Node) (stop : Nat) : Node :=
  let fields : Fields Node Kind.callSignature.layout :=
    .optionalMany (types.map Delimited.items) (.many parameters.items (.optional result (.derived .nil)))
  match keyword with
  | none => .inContext ctx ⟨(types.getD parameters).span.start, stop⟩ .callSignature fields
  | some t => .inContext ctx ⟨t.span.start, stop⟩ .constructSignature fields

def signatureStart {r} : Body r Token :=
  .guard (fun _ t => t.kind == .leftParen || t.kind == .less) (.peek .normal)

def callStart : Body .call_signature (Option Token) :=
  .map (fun _ => none) signatureStart

def constructStart : Body .call_signature (Option Token) :=
  .map (fun (_, t) => some t) (.seq (.look (.seq (tok .kwNew) signatureStart)) (typeKeyword .kwNew))

def memberParameters {r} : Body r Delimited :=
  .map Prod.snd (.seq (signatureDelimiter .leftParen)
    (.within (.parameters .ordinary) (.ref .parameter_list)))

def memberResult {r} : Body r (Option Node) :=
  .map Prod.snd (.seq (.validate (fun ctx t =>
    if !ctx.flags.typeProbe && t.kind == .arrow then some t.span.start else none) (.peek .normal))
    (opt (.ref .signature_return)))

def checkedStop {r} (ending : Body r Initial.Terminator) : Body r Nat :=
  .map Prod.snd (.seq (.validate (fun ctx (t, term) =>
    if !ctx.flags.typeProbe && term.isNone then some t.span.start else none)
    (.seq (.peek .normal) (opt ending))) .here)

def memberStop {r} : Body r Nat :=
  checkedStop (.ref .type_member_terminator)

def signatureTail {r} : Body r (Option Delimited × Delimited × Option Node × Nat) :=
  .seq (opt (.ref .type_parameters)) (.seq memberParameters (.seq memberResult memberStop))

def signaturePart (label : Alternative .call_signature) (head : Body .call_signature (Option Token)) :
    Body .call_signature Node :=
  .tag label (.mapWithContext (fun ctx (kw, types, args, result, stop) =>
    Node.signature ctx kw types args result stop)
    (.seq head (.cut signatureTail)))

def callSignature : Body .call_signature Node :=
  .choice (signaturePart ⟨"call", by decide⟩ callStart)
    (signaturePart ⟨"construct", by decide⟩ constructStart)

end Spec.TypeScript.Full
