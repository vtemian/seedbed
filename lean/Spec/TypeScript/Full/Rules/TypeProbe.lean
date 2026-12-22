import Spec.TypeScript.Full.Rules.TypeArguments
import Spec.TypeScript.Full.Rules.Yield
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial (tok)

def expressionTypeList : Body .type_arguments_in_expression Delimited :=
  .tag ⟨"list", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (.tok .typeDelimiter .less)
      (.commaItems (.ref .type_argument) true true) (tok .greater)))

def excludesTypeArguments (k : TokenKind) : Bool :=
  k == .less || k == .greater || k == .plus || k == .minus ||
    splitPunctuator .typeDelimiter k == some .greater

def followsTypeList (label : Alternative .type_arguments_in_expression)
    (test : Initial.Context → Token → Bool) : Body .type_arguments_in_expression Token :=
  .tag label (.guard test (.peek .normal))

def canFollowTypeArguments : Body .type_arguments_in_expression Token :=
  let call := followsTypeList ⟨"call", by decide⟩ (fun _ t => t.kind == .leftParen)
  let template := followsTypeList ⟨"template", by decide⟩ (fun _ t =>
    t.kind == .templateHead || t.kind == .noSubstitutionTemplateLiteral)
  let newline := followsTypeList ⟨"line_break", by decide⟩ (fun _ t => t.precedingLineBreak)
  let binary := followsTypeList ⟨"binary", by decide⟩ (fun ctx t => binaryLead ctx t.kind)
  let boundary : Body .type_arguments_in_expression Token :=
    .tag ⟨"boundary", by decide⟩ (.map Prod.fst (.seq (.peek .normal) (.negative expressionStart)))
  .guard (fun _ t => !excludesTypeArguments t.kind)
    (.choice call (.choice template (.choice newline (.choice binary boundary))))

def typeArgumentsInExpression : Body .type_arguments_in_expression Delimited :=
  .attempt (.map Prod.fst (.seq expressionTypeList canFollowTypeArguments))

end Spec.TypeScript.Full
