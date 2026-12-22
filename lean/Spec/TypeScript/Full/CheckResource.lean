import Spec.TypeScript.Full.CheckVariable
import Spec.TypeScript.Full.CheckJump

namespace Spec.TypeScript.Full

private def statementKind (v : Visit) : Option DeclarationKind := do
  guard (v.node.kind == .variableStatement)
  (← v.node.atRole "declarationList").flags.declarationKind

private def unblocked (_ : CheckEnv) (v : Visit) : Option Span := do
  let kind ← statementKind v
  guard (kind != .var)
  let a ← v.path.find? (·.parent.kind != .labeledStatement)
  let owner := a.parent.kind
  guard (owner.iteration || owner == .ifStatement || owner == .withStatement)
  return v.node.span

private def resourceModifier (_ : CheckEnv) (v : Visit) : Option Span := do
  let kind ← statementKind v
  guard kind.resource
  let m ← (v.node.childrenAt "modifiers").find? fun m =>
    m.kind == .exportKeyword || m.kind == .defaultKeyword || m.kind == .declareKeyword
  return m.span

private def resourceAwait (inStatic : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .variableDeclarationList && !v.node.flags.ambient &&
    v.node.flags.declarationKind == some .awaitUsing)
  let a ← v.path.head?
  guard (a.parent.kind != .forInStatement)
  guard (!(a.parent.kind == .variableStatement && v.path[1]?.any
    (fun p => p.parent.kind == .caseClause || p.parent.kind == .defaultClause)))
  let container := v.path.find? (·.parent.kind.jumpBoundary)
  guard (container.any (fun p => p.parent.kind == .classStaticBlockDeclaration) == inStatic)
  if inStatic then return v.node.span
  guard (!v.node.flags.awaitContext && !(env.externalModule && v.topLevel))
  let .ok word := Initial.scan env.src v.node.span.start .normal env.kind.mode | none
  return word.span

def resourceChecks : List SyntaxCheck :=
  [⟨.variable_context, ⟨"unblocked", by decide⟩, rfl, unblocked⟩,
   ⟨.variable_context, ⟨"resource_modifiers", by decide⟩, rfl, resourceModifier⟩,
   ⟨.variable_context, ⟨"await_using", by decide⟩, rfl, resourceAwait false⟩,
   ⟨.variable_context, ⟨"static_resource", by decide⟩, rfl, resourceAwait true⟩]

private def resourceResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (resourceChecks)).map fun i => i.alternative.val).getD "pass"

example : resourceResult "if(x)let a;" =
    some "unblocked" := by decide +kernel
example : resourceResult "if(x){let a;}" =
    some "pass" := by decide +kernel
example : resourceResult "export using x=y;" =
    some "resource_modifiers" := by decide +kernel
example : resourceResult "await using x=y;" =
    some "await_using" := by decide +kernel
example : resourceResult "await using x=y;export {};" =
    some "pass" := by decide +kernel
example : resourceResult "class C{static{await using x=y;}}" =
    some "static_resource" := by decide +kernel

end Spec.TypeScript.Full
