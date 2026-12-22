import Spec.TypeScript.Full.CheckGeneric

namespace Spec.TypeScript.Full

private def predicateOwner : Kind → Bool
  | .arrowFunction | .callSignature | .functionDeclaration | .functionExpression
  | .functionType | .methodDeclaration | .methodSignature => true
  | _ => false

private def bindsElement (src : Source) (key : List Nat) (p : Node) : Bool :=
  (p.atRole "name").any fun name =>
    name.kind.bindingPattern && (name.visits []).any fun v =>
      v.node.decodedName src == some key &&
        v.path.all fun a => (a.parent.kind.bindingPattern && a.role == "elements") ||
          (a.parent.kind == .bindingElement && a.role == "name")

private def predicateIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .predicate_check × Span) := do
  let n := v.node
  guard (n.kind == .typePredicate)
  let a ← v.path.head?
  if a.role != "type" || !predicateOwner a.parent.kind then
    return (⟨"placement", by decide⟩, n.span)
  let subject ← n.atRole "parameterName"
  let key ← subject.decodedName env.src
  let params := a.parent.childrenAt "parameters"
  let direct := params.find? fun p =>
    (p.atRole "name").any fun name => name.decodedName env.src == some key
  if let some p := direct then
    guard (p.hasRole "dotDotDotToken" && params.getLast?.any (·.span == p.span))
    return (⟨"rest", by decide⟩, subject.span)
  if params.any (bindsElement env.src key) then return (⟨"binding", by decide⟩, subject.span)
  return (⟨"missing", by decide⟩, subject.span)

def predicateChecks : List SyntaxCheck :=
  [.fromChoice predicateIssue rfl ⟨"placement", by decide⟩,
   .fromChoice predicateIssue rfl ⟨"rest", by decide⟩,
   .fromChoice predicateIssue rfl ⟨"binding", by decide⟩,
   .fromChoice predicateIssue rfl ⟨"missing", by decide⟩]

private def predicateResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (predicateChecks)).map fun i => i.alternative.val).getD "pass"

example : predicateResult "type T=this is X" =
    some "placement" := by decide +kernel
example : predicateResult "type F=(...a:T[])=>a is T[]" =
    some "rest" := by decide +kernel
example : predicateResult "type F=({a:[b]}:T)=>b is U" =
    some "binding" := by decide +kernel
example : predicateResult "type F=({a:b}:T)=>a is U" =
    some "missing" := by decide +kernel
example : predicateResult "type F=(x:T)=>x is U" =
    some "pass" := by decide +kernel
example : predicateResult "type F=(x:T)=>asserts x" =
    some "pass" := by decide +kernel
example : predicateResult "interface F{isT():this is T}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
