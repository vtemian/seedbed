import Spec.TypeScript.Tree

namespace Spec.TypeScript.Initial

private def delimited (left right : Token) (stop : Nat) (values : List Node)
    (trailingComma : Bool := false) : Delimited :=
  ⟨⟨left.span.start, right.span.stop⟩, ⟨⟨left.span.stop, stop⟩, values, trailingComma⟩⟩

private def attachedArguments : Body .type Delimited :=
  let opening := Form.guard (fun _ t => !t.precedingLineBreak) (.tok .typeDelimiter .less)
  .map Prod.snd (.look opening ⋄ .ref .type_arguments)

private def typeRule : Grammar.body Value .type :=
  .choice
    (action ⟨"number", by decide⟩ (fun t => .mk t.span .numberKeyword) (tok .kwNumber))
    (action ⟨"reference", by decide⟩
      (fun (name, args, stop) =>
        .mk ⟨name.span.start, stop⟩ (.typeReference name (args.map Delimited.items)))
      (identAs .genericType ⋄ opt attachedArguments ⋄ .here))

def typeArgumentName (ctx : Context) (kind : TokenKind) : Bool :=
  NameRole.ordinary.accepts kind &&
    !(ctx.flags.awaitContext && kind == .kwAwait || ctx.flags.yieldContext && kind == .kwYield)

theorem typeArgumentName_root (mode : Mode) (kind : TokenKind) :
    typeArgumentName (.root mode) kind = NameRole.ordinary.accepts kind := by
  simp [typeArgumentName]

theorem enter_type_root (mode : Mode) : (Context.root mode).enter .type = Context.root mode := rfl

def typeArgument : Body .type_arguments Node :=
  let reserved := Form.guard (fun ctx t => !typeArgumentName ctx t.kind)
    (.name .normal .genericType)
  let start := Form.guard (fun _ hit => hit.isNone) (opt (.look reserved))
  .map Prod.snd (start ⋄ .ref .type)

private def typeArguments : Grammar.body Value .type_arguments :=
  action ⟨"list", by decide⟩
    (fun (left, first, rest, stop, right) => delimited left right stop (first :: rest.map Prod.snd))
    (.tok .typeDelimiter .less ⋄ typeArgument ⋄ .many (tok .comma ⋄ typeArgument) ⋄
     .here ⋄ .tok .typeDelimiter .greater)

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
  | .type => some (.within .type typeRule)
  | .type_arguments => some typeArguments
  | .annotation => some annotation
  | .type_parameter => some typeParameter
  | .type_parameters => some typeParameters
  | .parameter_list => some parameterList
  | _ => none

end Spec.TypeScript.Initial
