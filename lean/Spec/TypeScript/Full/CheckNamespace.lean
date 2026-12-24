import Spec.TypeScript.Full.CheckAmbientModule

namespace Spec.TypeScript.Full

private def namespaceIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .namespace_check × Span) := do
  let n := v.node
  let a :: outer := v.path | none
  if n.kind == .namespaceExportDeclaration then
    if a.parent.kind != .sourceFile then return (⟨"nested", by decide⟩, n.span)
    if !env.externalModule then return (⟨"script", by decide⟩, n.span)
    guard (!env.kind.ambient)
    return (⟨"declaration", by decide⟩, n.span)
  guard (a.parent.kind == .moduleBlock)
  let owner := (← outer.head?).parent
  guard (owner.kind == .moduleDeclaration && !owner.ambientModule)
  if let some source := n.externalSpecifier then
    guard (source.kind == .stringLiteral)
    if n.kind == .exportDeclaration then return (⟨"reexport", by decide⟩, source.span)
    guard (n.kind == .importDeclaration || n.kind == .importEqualsDeclaration)
    return (⟨"external_import", by decide⟩, source.span)
  if n.kind == .exportDeclaration then
    guard (!n.flags.ambient && !n.hasRole "moduleSpecifier")
    guard ((n.atRole "exportClause").any (·.kind == .namedExports))
    return (⟨"local_export", by decide⟩, n.span)
  let .mk _ .exportAssignment (.optionalMany _ (.flag equals _)) _ := n | none
  if equals then return (⟨"assignment", by decide⟩, n.span)
  return (⟨"default", by decide⟩, n.span)

def namespaceChecks : List SyntaxCheck :=
  [.fromChoice namespaceIssue rfl ⟨"external_import", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"reexport", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"local_export", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"assignment", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"default", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"nested", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"script", by decide⟩,
   .fromChoice namespaceIssue rfl ⟨"declaration", by decide⟩]

private def namespaceResult (text : String) (kind : FileKind := .ts) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) kind | none
  let some i := file.checkWith namespaceChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : namespaceResult "namespace N{import 'm';}" =
    some ("external_import", ⟨19, 22⟩) := by decide +kernel
example : namespaceResult "namespace A.B{import X=require('m');}" =
    some ("external_import", ⟨31, 34⟩) := by decide +kernel
example : namespaceResult "namespace N{export * from 'm'}" =
    some ("reexport", ⟨26, 29⟩) := by decide +kernel
example : namespaceResult "namespace N{export {x};}" =
    some ("local_export", ⟨12, 23⟩) := by decide +kernel
example : namespaceResult "namespace N{export=x;}" =
    some ("assignment", ⟨12, 21⟩) := by decide +kernel
example : namespaceResult "namespace N{export default x;}" =
    some ("default", ⟨12, 29⟩) := by decide +kernel
example : namespaceResult "namespace N{export as namespace X;}" =
    some ("nested", ⟨12, 34⟩) := by decide +kernel
example : namespaceResult "export as namespace X;" .dts =
    some ("script", ⟨0, 22⟩) := by decide +kernel
example : namespaceResult "export as namespace X;export {};" =
    some ("declaration", ⟨0, 22⟩) := by decide +kernel
example : namespaceResult "export as namespace X;export {};" .dts =
    some ("pass", ⟨0, 0⟩) := by decide +kernel
example : namespaceResult "declare namespace A.B{export {x};}" =
    some ("pass", ⟨0, 0⟩) := by decide +kernel
example : namespaceResult "namespace N{import X=A.B;}" =
    some ("pass", ⟨0, 0⟩) := by decide +kernel
example : namespaceResult "declare module 'm'{import 'n';export=x;}" =
    some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
