import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (tok)

def jsdocAllType : Body .jsdoc_all_type Node :=
  .tag ⟨"star", by decide⟩ (.mapWithContext (fun ctx t => Node.inContext ctx t.span .jSDocAllType .nil)
    (.tok .typeDelimiter .star))

def unknownBoundary : TokenKind → Bool
  | .comma | .rightBrace | .rightParen | .greater | .equal | .bar => true
  | _ => false

def jsdocQuestionType : Body .jsdoc_question_type Node :=
  let question : Body .jsdoc_question_type Token := .tok .typeDelimiter .question
  let unknown := Initial.Form.seq question
    (.guard (fun _ t => unknownBoundary t.kind) (.peek .typeDelimiter))
  let missing := missingTypeAt (r := .jsdoc_question_type)
    (.guard (fun _ t => t.kind == .rightBracket || t.kind == .colon) (.peek .normal))
  let operand : Body .jsdoc_question_type Node := .choice missing (.ref .type)
  .choice (.tag ⟨"unknown", by decide⟩ (.mapWithContext (fun ctx (t, _) =>
      Node.inContext ctx t.span .jSDocUnknownType .nil) unknown))
    (.tag ⟨"nullable", by decide⟩ (.mapWithContext (fun ctx (t, n) =>
      Node.inContext ctx ⟨t.span.start, n.span.stop⟩ .jSDocNullableType (.child n (.flag false .nil)))
      (.seq question (.cut operand))))

def bangReferenceName : TokenKind → Bool
  | .kwKeyof | .kwReadonly | .kwUnique | .kwInfer | .kwNew => true
  | _ => false

def bangOperand : Body .jsdoc_non_nullable_type Node :=
  let name : Body .jsdoc_non_nullable_type Token :=
    .guard (fun _ t => bangReferenceName t.kind) (.peek .normal)
  .choice (missingConstituent .intersection)
    (.choice (.map Prod.snd (.seq name (.ref .type_reference))) (.ref .primary_type))

def jsdocNonNullableType : Body .jsdoc_non_nullable_type Node :=
  .tag ⟨"bang", by decide⟩ (.mapWithContext (fun ctx (t, n) =>
    Node.inContext ctx ⟨t.span.start, n.span.stop⟩ .jSDocNonNullableType (.child n (.flag false .nil)))
    (.seq (tok .bang) (.cut bangOperand)))

end Spec.TypeScript.Full
