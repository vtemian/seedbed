import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

private def uniqueOwner (span : Span) (path : List Ancestor) :
    Option (Alternative .type_operator_check × Span) := do
  let a :: outer := path.dropWhile (·.parent.kind == .parenthesizedType) | none
  let owner := a.parent
  match owner.kind with
  | .variableDeclaration =>
    let name ← owner.atRole "name"
    if name.kind != .identifier then return (⟨"binding", by decide⟩, span)
    let list :: stmt :: _ := outer | return (⟨"variable", by decide⟩, span)
    if list.parent.kind != .variableDeclarationList || stmt.parent.kind != .variableStatement then
      return (⟨"variable", by decide⟩, span)
    guard (list.parent.flags.declarationKind != some .const)
    return (⟨"constant", by decide⟩, name.span)
  | .propertyDeclaration =>
    guard (!(owner.hasModifier .staticKeyword && owner.hasModifier .readonlyKeyword))
    return (⟨"class_property", by decide⟩, (← owner.atRole "name").span)
  | .propertySignature =>
    guard (!(owner.hasModifier .readonlyKeyword))
    return (⟨"property", by decide⟩, (← owner.atRole "name").span)
  | _ => return (⟨"placement", by decide⟩, span)

private def typeOperatorIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .type_operator_check × Span) := do
  let .mk span .typeOperator (.token op _ (.child ty .nil)) _ := v.node | none
  if op == .kwReadonly then
    guard (ty.kind != .arrayType && ty.kind != .tupleType)
    let .ok t := Initial.scan env.src span.start .normal env.kind.mode | none
    return (⟨"readonly", by decide⟩, t.span)
  guard (op == .kwUnique)
  if ty.kind != .symbolKeyword then return (⟨"symbol", by decide⟩, ty.span)
  uniqueOwner span v.path

def typeOperatorChecks : List SyntaxCheck :=
  [.fromChoice typeOperatorIssue rfl ⟨"readonly", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"symbol", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"binding", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"variable", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"constant", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"class_property", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"property", by decide⟩,
   .fromChoice typeOperatorIssue rfl ⟨"placement", by decide⟩]

private def typeOperatorResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (typeOperatorChecks)).map fun i => i.alternative.val).getD "pass"

example : typeOperatorResult "type T=readonly (A[])" =
    some "readonly" := by decide +kernel
example : typeOperatorResult "type T=readonly [A]" =
    some "pass" := by decide +kernel
example : typeOperatorResult "type T=unique number" =
    some "symbol" := by decide +kernel
example : typeOperatorResult "const [x]:unique symbol=v" =
    some "binding" := by decide +kernel
example : typeOperatorResult "for(const x:unique symbol=v;;);" =
    some "variable" := by decide +kernel
example : typeOperatorResult "let x:(unique symbol)" =
    some "constant" := by decide +kernel
example : typeOperatorResult "const x:(unique symbol)=v" =
    some "pass" := by decide +kernel
example : typeOperatorResult "class C{readonly x:unique symbol}" =
    some "class_property" := by decide +kernel
example : typeOperatorResult "class C{static readonly x:unique symbol}" =
    some "pass" := by decide +kernel
example : typeOperatorResult "interface I{x:unique symbol}" =
    some "property" := by decide +kernel
example : typeOperatorResult "interface I{readonly x:unique symbol}" =
    some "pass" := by decide +kernel
example : typeOperatorResult "type T=unique symbol" =
    some "placement" := by decide +kernel

end Spec.TypeScript.Full
