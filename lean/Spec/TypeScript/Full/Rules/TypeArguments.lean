import Spec.TypeScript.Full.Rules.TypeReference

namespace Spec.TypeScript.Full

open Initial (tok)

def typeArgumentLead (ctx : Initial.Context) : TokenKind → Bool
  | .kwVoid | .kwNull | .kwThis | .kwTypeof | .kwNew | .kwTrue | .kwFalse
  | .kwImport | .kwFunction | .leftBrace | .leftBracket | .less
  | .bar | .ampersand | .stringLiteral | .numericLiteral | .bigIntLiteral
  | .star | .question | .bang | .ellipsis | .noSubstitutionTemplateLiteral
  | .templateHead => true
  | k => Initial.NameRole.ordinary.accepts k && ctx.permitsReference k

def parameterOrTypeLead (ctx : Initial.Context) : TokenKind → Bool
  | .kwYield | .kwAwait | .privateIdentifier | .at
  | .kwConst | .kwDefault | .kwExport | .kwIn => true
  | k => typeArgumentLead ctx k

def parenthesizedTypeLead (ctx : Initial.Context) (k : TokenKind) : Bool :=
  k == .rightParen || parameterOrTypeLead ctx k

def signedTypeStart {r} : Body r Unit :=
  .look (.seq (tok .minus) .numberAhead)

def groupedTypeStart {r} : Body r Unit :=
  let inner : Body r Unit := .choice
    (.map (fun _ => ()) (.guard (fun ctx t => parenthesizedTypeLead ctx t.kind) (.peek .normal)))
    signedTypeStart
  .look (.seq (tok .leftParen)
    (.seq (.many (.attempt (tok .leftParen))) (.choice (.attempt inner) (.map (fun _ => ()) .malformedToken))))

def typeStart {r} (first : Body r Token) : Body r Unit :=
  .choice groupedTypeStart
    (.choice (.map (fun _ => ()) (.guard (fun ctx t => typeArgumentLead ctx t.kind) first))
      signedTypeStart)

def typeAhead {r} : Body r Unit :=
  .choice (.attempt (typeStart (.peek .normal)))
    (.map (fun _ => ()) (.guard (fun _ k => k != .privateName) .malformedToken))

def typeArgumentStart : Body .type_argument Unit :=
  typeStart (.validate (fun _ t =>
    if t.kind == .comma then some t.span.start else none) (.peek .normal))

def typeArgument : Body .type_argument Node :=
  .tag ⟨"type", by decide⟩ (.map Prod.snd (.seq typeArgumentStart (.ref .type)))

def missingTypeAt {r : Rule} (boundary : Body r Token) : Body r Node :=
  let probe : Body r Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  .map (fun (ctx, pos, _) =>
    let name := Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)
    Node.reference ctx name none pos)
    (.seq probe (.seq .here boundary))

def missingTypeArgument {r : Rule} : Body r Node :=
  missingTypeAt (nextKind .comma)

def typeListItem {r : Rule} : Body r Node :=
  .choice missingTypeArgument (.ref .type_argument)

def typeArgumentClose {r} : Body r Token :=
  .map Prod.snd (.seq (.validate (fun _ t =>
    if t.kind == .greater then none else some t.span.start) (.peek .typeDelimiter))
    (.tok .typeDelimiter .greater))

def typeClose {r} (kind : TokenKind) (right : Body r Token) : Body r Token :=
  let probe : Body r Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let mismatch : Body r Token := .guard (fun _ t => t.kind != kind) (.peek .typeDelimiter)
  let missing := Initial.Form.map (fun (_, p, _) => Token.mk kind ⟨p, p⟩ [] .typeDelimiter .plain)
    (.seq probe (.seq .here mismatch))
  .choice missing right

def typeArguments : Body .type_arguments Delimited :=
  .tag ⟨"list", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (.tok .typeDelimiter .less)
      (.commaItems typeListItem true true) (typeClose .greater typeArgumentClose)))

end Spec.TypeScript.Full
