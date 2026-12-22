import Spec.TypeScript.Full.Rules.Signature

namespace Spec.TypeScript.Full

open Initial (opt tok)

def literalPropertyToken {r} : Body r Token :=
  .choice (.choice (.name .normal .property) (tok .privateIdentifier))
    (.choice (tok .stringLiteral) (.choice (tok .numericLiteral) (tok .bigIntLiteral)))

def accessorLead {r} (getter : Bool) : Body r Token :=
  let word := if getter then TokenKind.kwGet else .kwSet
  let ahead : Body r Unit := .look
    (.seq (tok word) (.choice (tok .leftBracket) literalPropertyToken))
  .map Prod.snd (.seq ahead (typeKeyword word))

def accessorKeyword (getter : Bool) : Body .accessor_signature Token :=
  accessorLead getter

def accessorStop : Body .accessor_signature Nat :=
  .map Prod.snd (.seq (.validate (fun _ t =>
    if t.kind == .leftBrace then some t.span.start else none) (.peek .normal)) memberStop)

def accessorTail : Body .accessor_signature (Node × Option Delimited × Delimited × Option Node × Nat) :=
  .seq (.ref .property_name) (.seq (opt (.ref .type_parameters))
    (.seq memberParameters (.seq (opt (returnAfter .colon)) accessorStop)))

def Node.accessor (ctx : Initial.Context) (getter : Bool) (t : Token) (name : Node)
    (types : Option Delimited) (args : Delimited) (ty : Option Node) (stop : Nat) : Node :=
  let fields : Fields Node Kind.getAccessor.layout :=
    .optionalMany none (.child name (.optionalMany (types.map Delimited.items)
      (.many args.items (.optional ty (.optional none (.derived .nil))))))
  if getter then .inContext ctx ⟨t.span.start, stop⟩ .getAccessor fields
  else .inContext ctx ⟨t.span.start, stop⟩ .setAccessor fields

def accessorPart (label : Alternative .accessor_signature) (getter : Bool) :
    Body .accessor_signature Node :=
  .tag label (.mapWithContext (fun ctx (t, name, types, args, ty, stop) =>
    Node.accessor ctx getter t name types args ty stop)
    (.seq (accessorKeyword getter) (.cut accessorTail)))

def accessorSignature : Body .accessor_signature Node :=
  .choice (accessorPart ⟨"getter", by decide⟩ true)
    (accessorPart ⟨"setter", by decide⟩ false)

end Spec.TypeScript.Full
