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

def accessorTailWith {α : Type} (ending : Body .accessor_signature α) :
    Body .accessor_signature (Node × Option Delimited × Delimited × Option Node × α) :=
  .seq (.ref .property_name) (.seq (opt (.ref .type_parameters))
    (.seq memberParameters (.seq (opt (returnAfter .colon)) ending)))

def accessorTail : Body .accessor_signature (Node × Option Delimited × Delimited × Option Node × Nat) :=
  accessorTailWith accessorStop

def Node.accessor (ctx : Initial.Context) (getter : Bool) (t : Token) (name : Node)
    (types : Option Delimited) (args : Delimited) (ty : Option Node) (stop : Nat)
    (body : Option Node := none) : Node :=
  let fields : Fields Node Kind.getAccessor.layout :=
    .optionalMany none (.child name (.optionalMany (types.map Delimited.items)
      (.many args.items (.optional ty (.optional body (.derived .nil))))))
  if getter then .inContext ctx ⟨t.span.start, stop⟩ .getAccessor fields
  else .inContext ctx ⟨t.span.start, stop⟩ .setAccessor fields

def accessorPart (label : Alternative .accessor_signature) (getter : Bool) :
    Body .accessor_signature Node :=
  .tag label (.mapWithContext (fun ctx (t, name, types, args, ty, stop) =>
    Node.accessor ctx getter t name types args ty stop)
    (.seq (accessorKeyword getter) (.cut accessorTail)))

def accessorBodyPart (label : Alternative .accessor_signature) (getter : Bool) :
    Body .accessor_signature Node :=
  let body : Body .accessor_signature Node := .map Prod.snd
    (.seq (nextKind .leftBrace) (.cut (.within (.functionBody .ordinary) (.ref .function_body))))
  .tag label (.mapWithContext (fun ctx (t, name, types, args, ty, block) =>
    Node.accessor ctx getter t name types args ty block.span.stop (some block))
    (.seq (accessorKeyword getter) (accessorTailWith body)))

def accessorSignature : Body .accessor_signature Node :=
  .choice (accessorBodyPart ⟨"getter_body", by decide⟩ true)
    (.choice (accessorBodyPart ⟨"setter_body", by decide⟩ false)
      (.choice (accessorPart ⟨"getter", by decide⟩ true)
        (accessorPart ⟨"setter", by decide⟩ false)))

end Spec.TypeScript.Full
