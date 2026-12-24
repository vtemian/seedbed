import Spec.TypeScript.Full.CheckImportArgument
import Spec.TypeScript.Full.CheckImportClause
import Spec.TypeScript.Full.CheckObject

namespace Spec.TypeScript.Full

private abbrev AttributeIssue := Alternative .attribute_check × Span

private def resolutionOverride (src : Source) (attrs : Node) : Except AttributeIssue Bool := do
  let [entry] := attrs.childrenAt "elements"
    | throw (⟨"count", by decide⟩, attrs.span)
  let some key := entry.atRole "name" | return false
  let literal := fun (n : Node) => n.kind == .stringLiteral || n.kind == .noSubstitutionTemplateLiteral
  if !literal key then return false
  if key.propertyKey src != some (Initial.ascii "resolution-mode") then
    throw (⟨"key", by decide⟩, key.span)
  let some value := entry.atRole "value" | return false
  if !literal value then return false
  let mode := value.propertyKey src
  if mode != some (Initial.ascii "import") && mode != some (Initial.ascii "require") then
    throw (⟨"mode", by decide⟩, value.span)
  return true

private def assertionOption (env : CheckEnv) (call : Node) : Option Span := do
  guard ((call.atRole "expression").any (importTarget env.src))
  let _ :: options :: _ := call.childrenAt "arguments" | none
  guard (options.kind == .objectLiteralExpression)
  let prop ← (options.childrenAt "properties").find? fun p =>
    p.kind == .propertyAssignment && (p.atRole "name").any (·.identifierIs env.src "assert")
  return (← prop.atRole "name").span

private def attributeIssue (env : CheckEnv) (v : Visit) : Option AttributeIssue := do
  let n := v.node
  if n.kind == .callExpression then return (⟨"obsolete", by decide⟩, ← assertionOption env n)
  if n.kind == .importAttribute then
    let _ :: decl :: _ := v.path | none
    guard (decl.parent.kind != .importType)
    let value ← n.atRole "value"
    guard (value.kind != .stringLiteral)
    return (⟨"string", by decide⟩, ← operandSpan env value)
  let .mk span .importAttributes (.token kw _ _) _ := n | none
  let owner := (← v.path.head?).parent
  let mode := resolutionOverride env.src n
  let valid := match mode with | .ok true => true | _ => false
  guard (!(owner.typeOnlyModule && valid))
  if kw == .kwAssert then return (⟨"obsolete", by decide⟩, ← env.firstToken n)
  if owner.kind == .importType then
    let .error issue := mode | none
    return issue
  if owner.typeOnlyModule then return (⟨"type_only", by decide⟩, span)
  guard valid
  return (⟨"value_only", by decide⟩, span)

def attributeChecks : List SyntaxCheck :=
  [.fromChoice attributeIssue rfl ⟨"string", by decide⟩,
   .fromChoice attributeIssue rfl ⟨"count", by decide⟩,
   .fromChoice attributeIssue rfl ⟨"key", by decide⟩,
   .fromChoice attributeIssue rfl ⟨"mode", by decide⟩,
   .fromChoice attributeIssue rfl ⟨"type_only", by decide⟩,
   .fromChoice attributeIssue rfl ⟨"value_only", by decide⟩,
   .fromChoice attributeIssue rfl ⟨"obsolete", by decide⟩]

private def attributeResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (attributeChecks)).map fun i => i.alternative.val).getD "pass"

example : attributeResult "import 'x' with {k:0}" =
    some "string" := by decide +kernel
example : attributeResult "type X=import('x',{with:{}})" =
    some "count" := by decide +kernel
example : attributeResult "type X=import('x',{with:{'k':'v'}})" =
    some "key" := by decide +kernel
example : attributeResult "type X=import('x',{with:{'resolution-mode':'v'}})" =
    some "mode" := by decide +kernel
example : attributeResult "import type X from 'x' with {k:'v'}" =
    some "type_only" := by decide +kernel
example : attributeResult "export * from 'x' with {'resolution-mode':'require'}" =
    some "value_only" := by decide +kernel
example : attributeResult "export type * from 'x' assert {'resolution-mode':'import'}" =
    some "pass" := by decide +kernel
example : attributeResult "import 'x' assert {}" =
    some "obsolete" := by decide +kernel
example : attributeResult "import('x',{assert:{}})" =
    some "obsolete" := by decide +kernel
example : attributeResult "import('x',{'assert':{}})" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
