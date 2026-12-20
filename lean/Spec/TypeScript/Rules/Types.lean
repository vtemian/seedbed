import Spec.TypeScript.Tree

namespace Spec.TypeScript.Initial

private def delimited (left right : Token) (stop : Nat) (values : List Node)
    (trailingComma : Bool := false) : Delimited :=
  ⟨⟨left.span.start, right.span.stop⟩, ⟨⟨left.span.stop, stop⟩, values, trailingComma⟩⟩

private def attachedArguments : Body .type Delimited :=
  let opening := Form.guard (fun _ t => !t.precedingLineBreak) (.tok .typeDelimiter .less)
  .map Prod.snd (.look opening ⋄ .ref .type_arguments)

private def typeRule : Body .type Node :=
  .choice
    (.tag ⟨"number", by decide⟩
      (.map (fun t => .mk t.span .numberKeyword) (tok .kwNumber)))
    (.tag ⟨"reference", by decide⟩
      (.map (fun (name, args, stop) =>
        .mk ⟨name.span.start, stop⟩ (.typeReference name (args.map Delimited.items)))
        (identAs .genericType ⋄ opt attachedArguments ⋄ .here)))

def typeArgument : Body .type_arguments Node :=
  let reserved := Form.guard (fun _ t => !NameRole.ordinary.accepts t.kind)
    (.name .normal .genericType)
  let start := Form.guard (fun _ hit => hit.isNone) (opt (.look reserved))
  .map Prod.snd (start ⋄ .ref .type)

private def typeArguments : Body .type_arguments Delimited :=
  .tag ⟨"list", by decide⟩
    (.map (fun (left, first, rest, stop, right) =>
      delimited left right stop (first :: rest.map Prod.snd))
      (.tok .typeDelimiter .less ⋄ typeArgument ⋄ .many (tok .comma ⋄ typeArgument) ⋄
       .here ⋄ .tok .typeDelimiter .greater))

private def annotation : Body .annotation Node :=
  .tag ⟨"colon", by decide⟩ (.map Prod.snd (tok .colon ⋄ .ref .type))

private def typeParameter : Body .type_parameter Node :=
  .tag ⟨"plain", by decide⟩ (.map (fun name => .mk name.span (.typeParameter name)) ident)

private def typeParameters : Body .type_parameters Delimited :=
  .tag ⟨"list", by decide⟩
    (.map (fun (left, param, comma, stop, right) =>
      delimited left right stop [param] comma.isSome)
      (.tok .typeDelimiter .less ⋄ .ref .type_parameter ⋄ opt (tok .comma) ⋄
       .here ⋄ .tok .typeDelimiter .greater))

private def parameterList : Body .parameter_list Delimited :=
  .tag ⟨"parameters", by decide⟩
    (.map (fun (left, name, annot, stop, right) =>
      delimited left right stop [.mk ⟨name.span.start, stop⟩ (.parameter name annot)])
      (tok .leftParen ⋄ ident ⋄ opt (.ref .annotation) ⋄ .here ⋄ tok .rightParen))

def typeGrammar : Grammar Value
  | .type => some typeRule
  | .type_arguments => some typeArguments
  | .annotation => some annotation
  | .type_parameter => some typeParameter
  | .type_parameters => some typeParameters
  | .parameter_list => some parameterList
  | _ => none

end Spec.TypeScript.Initial
