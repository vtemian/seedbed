import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

private def checksArguments (src : Source) (n : Node) : Bool :=
  match n.kind with
  | .typeReference | .typeQuery | .newExpression | .jsxOpeningElement
  | .jsxSelfClosingElement => true
  | .expressionWithTypeArguments =>
    !(n.atRole "expression").any (·.kind == .importKeyword)
  | .callExpression =>
    match n.atRole "expression" with
    | some (.mk _ .importKeyword _ _) => false
    | some (.mk _ .metaProperty (.token .kwImport _ (.child name .nil)) _) =>
      !name.identifierIs src "defer"
    | _ => true
  | .taggedTemplateExpression =>
    !n.flags.optionalChain && !n.hasRole "questionDotToken"
  | _ => false

private def emptyAngles (env : CheckEnv) (xs : Initial.Items Node) : Option Span := do
  guard xs.values.isEmpty
  let .ok t := Initial.scan env.src xs.span.stop .typeDelimiter env.kind.mode | none
  guard (t.kind == .greater)
  return ⟨xs.span.start - 1, t.span.stop⟩

private def angleIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .angle_list × Span) := do
  let n := v.node
  if n.kind.classLike || n.kind.signature then
    let xs ← n.itemsAt "typeParameters"
    return (⟨"empty_parameters", by decide⟩, ← emptyAngles env xs)
  guard (checksArguments env.src n)
  let xs ← n.itemsAt "typeArguments"
  if xs.trailingComma then
    return (⟨"trailing_arguments", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)
  return (⟨"empty_arguments", by decide⟩, ← emptyAngles env xs)

def angleListChecks : List SyntaxCheck :=
  [.fromChoice angleIssue rfl ⟨"empty_parameters", by decide⟩,
   .fromChoice angleIssue rfl ⟨"empty_arguments", by decide⟩,
   .fromChoice angleIssue rfl ⟨"trailing_arguments", by decide⟩]

private def angleResult (text : String) (kind : FileKind := .ts) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) kind | none
  let some i := file.checkWith angleListChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : angleResult "class C< >{}" = some ("empty_parameters", ⟨7, 10⟩) := by decide +kernel
example : angleResult "function f<>(){}" = some ("empty_parameters", ⟨10, 12⟩) := by decide +kernel
example : angleResult "type X=A<\n >;" = some ("empty_arguments", ⟨8, 12⟩) := by decide +kernel
example : angleResult "type X=typeof A<>;" = some ("empty_arguments", ⟨15, 17⟩) := by decide +kernel
example : angleResult "class C extends A<T,>{}" =
    some ("trailing_arguments", ⟨19, 20⟩) := by decide +kernel
example : angleResult "f<T, >()" = some ("trailing_arguments", ⟨3, 4⟩) := by decide +kernel
example : angleResult "new C<>()" = some ("empty_arguments", ⟨5, 7⟩) := by decide +kernel
example : angleResult "f<>`x`" = some ("empty_arguments", ⟨1, 3⟩) := by decide +kernel
example : angleResult "<A<T,>/>" .tsx = some ("trailing_arguments", ⟨4, 5⟩) := by decide +kernel
example : angleResult "<A<>></A>" .tsx = some ("empty_arguments", ⟨2, 4⟩) := by decide +kernel
example : angleResult "type X<> = T;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "interface I<>{}" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "class C<T,>{}" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "type X=import('m')<>;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "import<>('m')" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "import.defer<>('m')" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "import<>;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : angleResult "a?.b<>`x`" = some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
