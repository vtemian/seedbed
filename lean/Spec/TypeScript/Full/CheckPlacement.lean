import Spec.TypeScript.Full.CheckModifier

namespace Spec.TypeScript.Full

private def misplacedElement (n : Node) : Option (Alternative .module_placement) :=
  match n with
  | .mk _ .importDeclaration _ _ | .mk _ .importEqualsDeclaration _ _ =>
    some ⟨"import", by decide⟩
  | .mk _ .exportDeclaration _ _ => some ⟨"export", by decide⟩
  | .mk _ .exportAssignment (.optionalMany _ (.flag equals _)) _ =>
    if equals then some ⟨"assignment", by decide⟩ else some ⟨"default", by decide⟩
  | .mk _ .moduleDeclaration _ _ =>
    if n.ambientModule then some ⟨"module", by decide⟩ else some ⟨"namespace", by decide⟩
  | _ => none

private def placementIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .module_placement × Span) := do
  let n := v.node
  let owner := (← v.path.head?).parent.kind
  if owner != .sourceFile && owner != .moduleBlock && owner != .moduleDeclaration then
    let issue ← misplacedElement n
    let .ok t := Initial.scan env.src n.span.start .normal env.kind.mode | none
    return (issue, t.span)
  guard (n.kind == .moduleDeclaration && !n.flags.namespaceKeyword && !n.flags.globalAugmentation)
  let name ← n.atRole "name"
  guard (name.kind == .identifier)
  return (⟨"keyword", by decide⟩, name.span)

def placementChecks : List SyntaxCheck :=
  [.fromChoice placementIssue rfl ⟨"import", by decide⟩,
   .fromChoice placementIssue rfl ⟨"export", by decide⟩,
   .fromChoice placementIssue rfl ⟨"assignment", by decide⟩,
   .fromChoice placementIssue rfl ⟨"default", by decide⟩,
   .fromChoice placementIssue rfl ⟨"namespace", by decide⟩,
   .fromChoice placementIssue rfl ⟨"module", by decide⟩,
   .fromChoice placementIssue rfl ⟨"keyword", by decide⟩]

private def placementResult (text : String) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  let some i := file.checkWith placementChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : placementResult "{ import 'm';}" = some ("import", ⟨2, 8⟩) := by decide +kernel
example : placementResult "{export import X=A.B;}" = some ("import", ⟨1, 7⟩) := by decide +kernel
example : placementResult "{export {x};}" = some ("export", ⟨1, 7⟩) := by decide +kernel
example : placementResult "{export = x;}" = some ("assignment", ⟨1, 7⟩) := by decide +kernel
example : placementResult "{export default x;}" = some ("default", ⟨1, 7⟩) := by decide +kernel
example : placementResult "{namespace N{}}" = some ("namespace", ⟨1, 10⟩) := by decide +kernel
example : placementResult "{module N{}}" = some ("namespace", ⟨1, 7⟩) := by decide +kernel
example : placementResult "{declare module 'm'{}}" = some ("module", ⟨1, 8⟩) := by decide +kernel
example : placementResult "{global{}}" = some ("module", ⟨1, 7⟩) := by decide +kernel
example : placementResult "module A.B{}" = some ("keyword", ⟨7, 8⟩) := by decide +kernel
example : placementResult "declare module N{}" = some ("keyword", ⟨15, 16⟩) := by decide +kernel
example : placementResult "namespace A.B{import X=A.B;}" =
    some ("pass", ⟨0, 0⟩) := by decide +kernel
example : placementResult "declare module 'm'{export = x;}" =
    some ("pass", ⟨0, 0⟩) := by decide +kernel
example : placementResult "declare global{}" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : placementResult "{import('m');}" = some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
