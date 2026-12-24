import Spec.TypeScript.Full.Rules.TypeArguments
import Spec.TypeScript.Full.Rules.Yield
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial (tok)

def expressionTypeList : Body .type_arguments_in_expression Delimited :=
  .tag ⟨"list", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (.tok .typeDelimiter .less)
      (.commaItems typeListItem true true) (tok .greater)))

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

def typeArgumentDiagnostic {r : Rule} : Body r Delimited :=
  let enabled : Body r Initial.Context := .guard (fun ctx _ => !ctx.flags.typeProbe) .context
  let retry : Body r Unit := .look (.within .typeProbe (.ref .type_arguments_in_expression))
  .map (fun (_, _, args) => args)
    (.seq enabled (.seq retry (.guard (fun _ _ => false) (.ref .type_arguments))))

def expressionArguments {r : Rule} : Body r Delimited :=
  .choice (.ref .type_arguments_in_expression) typeArgumentDiagnostic

def followingProperty {r : Rule} (optional : Bool) : Body r Unit :=
  let direct : Body r Unit := .look (.seq (tok .dot) (.ref .property_access))
  if optional then
    .choice direct (.look (.seq (tok .questionDot)
      (.guard (fun _ n => n.kind != .privateIdentifier) (.ref .property_access))))
  else direct

def instantiationSuffix {r : Rule} (label : Alternative r) (optional : Bool) : Body r Access :=
  .tag label (.map (fun (args, _) => .instantiation args.items)
    (.validate (fun _ (args, property) => if property.isSome then some args.span.start else none)
      (.seq expressionArguments (Initial.opt (followingProperty optional)))))

def accessSuffix : Body .left_hand_side Suffix :=
  takenSuffix (.choice (.map (fun args => .call args.items) callSuffix)
    (.choice (memberSuffix ⟨"property", by decide⟩ ⟨"element", by decide⟩
      ⟨"tagged", by decide⟩ ⟨"non_null", by decide⟩)
      (instantiationSuffix ⟨"instantiation", by decide⟩ true)))

end Spec.TypeScript.Full
