import Spec.TypeScript.Full.Rules.Call

namespace Spec.TypeScript.Full

open Initial (tok)

def typeArgumentLead (ctx : Initial.Context) : TokenKind → Bool
  | .kwVoid | .kwNull | .kwThis | .kwTypeof | .kwNew | .kwTrue | .kwFalse
  | .kwImport | .kwFunction | .leftBrace | .leftBracket | .leftParen | .less
  | .bar | .ampersand | .stringLiteral | .numericLiteral | .bigIntLiteral
  | .star | .question | .bang | .ellipsis | .noSubstitutionTemplateLiteral
  | .templateHead => true
  | k => Initial.NameRole.ordinary.accepts k && ctx.permitsReference k

def typeArgumentStart : Body .type_argument Unit :=
  let first : Body .type_argument Token := .validate (fun _ t =>
    if t.kind == .comma then some t.span.start else none) (.peek .normal)
  let number : Body .type_argument Token := .guard (fun _ t =>
    t.kind == .numericLiteral || t.kind == .bigIntLiteral) (.peek .normal)
  .choice (.map (fun _ => ()) (.guard (fun ctx t => typeArgumentLead ctx t.kind) first))
    (.look (.seq (tok .minus) number))

def typeArgument : Body .type_argument Node :=
  .tag ⟨"type", by decide⟩ (.map Prod.snd (.seq typeArgumentStart (.ref .type)))

def typeArgumentClose : Body .type_arguments Token :=
  .map Prod.snd (.seq (.validate (fun _ t =>
    if t.kind == .greater then none else some t.span.start) (.peek .typeDelimiter))
    (.tok .typeDelimiter .greater))

def typeArguments : Body .type_arguments Delimited :=
  .tag ⟨"list", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (.tok .typeDelimiter .less)
      (.commaItems (.ref .type_argument) true true) typeArgumentClose))

end Spec.TypeScript.Full
