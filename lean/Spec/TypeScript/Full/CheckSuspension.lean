import Spec.TypeScript.Full.CheckParameter

namespace Spec.TypeScript.Full

private def functionBoundary (k : Kind) : Bool :=
  k.signature || k == .indexSignature || k == .jSDocFunctionType

private def insideDefault : Bool → List Ancestor → Bool
  | _, [] => false
  | binding, a :: rest =>
    let k := a.parent.kind
    if functionBoundary k then false
    else if k == .parameter && (binding || a.role == "initializer") then true
    else insideDefault (binding || (k == .bindingElement && a.role == "initializer")) rest

private def suspensionKeyword (env : CheckEnv) (n : Node) : Option Span := do
  let .ok t := Initial.scan env.src n.span.start .normal env.kind.mode | none
  return t.span

private def parameterSuspension (kind : Kind) (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == kind && insideDefault false v.path)
  if kind == .awaitExpression then return v.node.span
  suspensionKeyword env v.node

private def awaitIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .await_check × Span) := do
  guard (v.node.kind == .awaitExpression)
  let container := v.path.find? fun a =>
    functionBoundary a.parent.kind || a.parent.kind == .classStaticBlockDeclaration
  if container.any (·.parent.kind == .classStaticBlockDeclaration) then
    return (⟨"static", by decide⟩, v.node.span)
  guard (!v.node.flags.awaitContext)
  let keyword ← suspensionKeyword env v.node
  if v.topLevel then
    guard (!env.externalModule)
    return (⟨"script", by decide⟩, keyword)
  return (⟨"context", by decide⟩, keyword)

private def yieldIssue (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .yieldExpression && !v.node.flags.yieldContext)
  suspensionKeyword env v.node

def suspensionChecks : List SyntaxCheck :=
  [.fromChoice awaitIssue rfl ⟨"context", by decide⟩,
   .fromChoice awaitIssue rfl ⟨"static", by decide⟩,
   .fromChoice awaitIssue rfl ⟨"script", by decide⟩,
   ⟨.yield_check, ⟨"context", by decide⟩, rfl, yieldIssue⟩,
   ⟨.parameter_default, ⟨"await", by decide⟩, rfl, parameterSuspension .awaitExpression⟩,
   ⟨.parameter_default, ⟨"yield", by decide⟩, rfl, parameterSuspension .yieldExpression⟩]

private def suspensionResult (text : String) : Option (Option (Rule × String × Span)) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return (file.checkWith suspensionChecks).map fun i => (i.rule, i.alternative.val, i.span)

example : suspensionResult "async function f(x=await y){}" =
    some (some (.parameter_default, "await", ⟨19, 26⟩)) := by decide +kernel
example : suspensionResult "async function f({y=await x}){}" =
    some (some (.parameter_default, "await", ⟨20, 27⟩)) := by decide +kernel
example : suspensionResult "function* f([x=yield y]){}" =
    some (some (.parameter_default, "yield", ⟨15, 20⟩)) := by decide +kernel
example : suspensionResult "function f(){await x;}" =
    some (some (.await_check, "context", ⟨13, 18⟩)) := by decide +kernel
example : suspensionResult "class C{static{await x;}}" =
    some (some (.await_check, "static", ⟨15, 22⟩)) := by decide +kernel
example : suspensionResult "await x;" =
    some (some (.await_check, "script", ⟨0, 5⟩)) := by decide +kernel
example : suspensionResult "yield x;" =
    some (some (.yield_check, "context", ⟨0, 5⟩)) := by decide +kernel
example : suspensionResult "await x;export {};" = some none := by decide +kernel
example : suspensionResult "function f(x=async()=>await y){}" = some none := by decide +kernel
example : suspensionResult "class C{static{async()=>await x;}}" = some none := by decide +kernel
example : suspensionResult "function* f(){yield x;}" = some none := by decide +kernel

end Spec.TypeScript.Full
