import Spec.TypeScript.Full.CheckAccessor
import Spec.TypeScript.Full.CheckOperator

namespace Spec.TypeScript.Full

private def decoratorChain : Bool → Node → Bool
  | _, .mk _ .identifier _ _ => true
  | allowCall, .mk _ .nonNullExpression (.child e _) _
  | allowCall, .mk _ .expressionWithTypeArguments (.child e _) _ => decoratorChain allowCall e
  | allowCall, .mk _ .callExpression (.child e (.optional none _)) _ =>
    allowCall && decoratorChain false e
  | _, .mk _ .propertyAccessExpression (.child e (.optional none _)) _ => decoratorChain false e
  | _, _ => false

private def canDecorate (owner : Node) (parents : List Ancestor) : Bool :=
  if owner.kind.classLike then true
  else if !parents.head?.any (·.parent.kind.classLike) then false
  else if owner.kind == .propertyDeclaration then
    !(owner.hasModifier .abstractKeyword || owner.hasModifier .declareKeyword)
  else (owner.kind.accessor || owner.kind == .methodDeclaration) && owner.hasRole "body"

private def decoratorIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .decorator_check × Span) := do
  let d := v.node
  guard (d.kind == .decorator)
  let a :: outer := v.path | none
  let owner := a.parent
  let k := owner.kind
  if !canDecorate owner outer then
    let overload := k == .methodDeclaration && !(owner.hasRole "body")
    let useOwner := k.accessor || k == .methodDeclaration || k == .propertyDeclaration ||
      k == .parameter
    let start := if useOwner then owner.span.start else d.span.start
    let .ok t := Initial.scan env.src start .normal env.kind.mode | none
    if overload then return (⟨"overload", by decide⟩, t.span)
    return (⟨"placement", by decide⟩, t.span)
  let mods := owner.childrenAt "modifiers"
  let prior := mods.takeWhile (·.span.start < d.span.start)
  if prior.any (fun m => ![Kind.decorator, .exportKeyword, .defaultKeyword].contains m.kind) then
    return (⟨"placement", by decide⟩, d.span)
  if prior.any (·.kind == .exportKeyword) then
    if prior.head?.any (·.kind == .decorator) then
      return (⟨"export_sides", by decide⟩, d.span)
    if mods.any (fun m => m.kind == .defaultKeyword && d.span.start < m.span.start) then
      return (⟨"placement", by decide⟩, d.span)
  let e ← d.atRole "expression"
  guard (e.kind != .parenthesizedExpression && !decoratorChain true e)
  return (⟨"expression", by decide⟩, ← operandSpan env e)

def decoratorChecks : List SyntaxCheck :=
  [.fromChoice decoratorIssue rfl ⟨"placement", by decide⟩,
   .fromChoice decoratorIssue rfl ⟨"overload", by decide⟩,
   .fromChoice decoratorIssue rfl ⟨"export_sides", by decide⟩,
   .fromChoice decoratorIssue rfl ⟨"expression", by decide⟩]

private def decoratorResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (decoratorChecks)).map fun i => i.alternative.val).getD "pass"

example : decoratorResult "@d function f(){}" =
    some "placement" := by decide +kernel
example : decoratorResult "class C{@d f();f(){}}" =
    some "overload" := by decide +kernel
example : decoratorResult "@a export @b class C{}" =
    some "export_sides" := by decide +kernel
example : decoratorResult "export @d default class C{}" =
    some "placement" := by decide +kernel
example : decoratorResult "@d().x class C{}" =
    some "expression" := by decide +kernel
example : decoratorResult "@(d().x) class C{}" =
    some "pass" := by decide +kernel
example : decoratorResult "@d export default class C{}" =
    some "pass" := by decide +kernel
example : decoratorResult "export default @d class C{}" =
    some "pass" := by decide +kernel
example : decoratorResult "class C{@ns.d<T>() x:T}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
