import Spec.TypeScript.Full.Rules.Declaration

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def className {r} : Body r Node :=
  .map Prod.snd (.seq (.negative (.seq (tok .kwImplements) (.name .normal .property)))
    (.ref .binding_identifier))

def Node.classHead (ctx : Initial.Context) (expression : Bool) (kw : Token) (name : Option Node)
    (types : Option Delimited) (heritage : Option (Items Node)) (body : Delimited) : Node :=
  let span : Span := ⟨kw.span.start, body.span.stop⟩
  let fields : Fields Node Kind.classDeclaration.layout :=
    .optionalMany none (.optional name (.optionalMany (types.map Delimited.items)
      (.optionalMany heritage (.many body.items .nil))))
  if expression then .inContext ctx span .classExpression fields
  else .inContext ctx span .classDeclaration fields

def classCore {r} (expression : Bool) : Body r Node :=
  let tail : Body r (Initial.Context × Option (Items Node) × Token × Delimited) :=
    .scopedSeq (fun (ctx : Initial.Context) => .classBody ctx.flags.declarationExport.isSome) .context
      (.seq heritageClauses (.seq (signatureDelimiter .leftBrace) (.ref .class_body)))
  .mapWithContext (fun ctx (kw, name, types, _, heritage, _, body) =>
    Node.classHead ctx expression kw name types heritage body)
    (.seq (typeKeyword .kwClass) (.cut (.seq (opt className) (.seq (opt (.ref .type_parameters)) tail))))

def classDeclaration : Body .class_declaration Node :=
  .tag ⟨"class", by decide⟩ (classCore false)

def classExpressionModifiers (mods : Items Node) : Node → Node
  | .mk s .classExpression (.optionalMany _ fs) flags =>
    .mk (modifiedSpan mods s) .classExpression (.optionalMany (some mods) fs) flags
  | n => n

def classExpression : Body .class_expression Node :=
  let decorators : Body .class_expression (Items Node) :=
    .map Prod.snd (.seq (nextKind .at) modifierGroups)
  .tag ⟨"class", by decide⟩ (.map (fun (mods, n) => match mods with
    | none => n
    | some ms => classExpressionModifiers ms n)
    (.scopedSeq (fun (mods : Option (Items Node)) =>
      .declarationHead (mods.bind exportModifier) false) (opt decorators) (classCore true)))

end Spec.TypeScript.Full
