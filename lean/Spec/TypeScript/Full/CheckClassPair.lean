import Spec.TypeScript.Full.CheckAccessor
import Spec.TypeScript.Full.CheckObject

namespace Spec.TypeScript.Full

def Node.memberKey (src : Source) (n : Node) : Option (Bool × List Nat) := do
  let name ← n.atRole "name"
  if name.kind == .privateIdentifier then
    let key ← replayName src (name.span.start + 1) name.span.stop
    return (true, key)
  return (false, ← name.propertyKey src)

def Node.accessLevel (n : Node) : Nat :=
  if n.hasModifier .privateKeyword then 0
  else if n.hasModifier .protectedKeyword then 1
  else 2

private def classPairIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .class_member_check × Span) := do
  let n := v.node
  guard (n.kind.accessor || n.kind == .methodDeclaration || n.kind == .propertyDeclaration)
  let owner := (← v.path.head?).parent
  guard owner.kind.classLike
  let key ← n.memberKey env.src
  let name ← n.atRole "name"
  let isStatic := n.hasModifier .staticKeyword
  if !owner.flags.ambient && isStatic && key == (false, Initial.ascii "prototype") then
    return (⟨"prototype", by decide⟩, name.span)
  guard n.kind.accessor
  let other ← (owner.childrenAt "members").find? fun m =>
    m.kind.accessor && m.kind != n.kind && m.hasModifier .staticKeyword == isStatic &&
      m.memberKey env.src == some key
  if n.hasModifier .abstractKeyword != other.hasModifier .abstractKeyword then
    return (⟨"accessor_abstract", by decide⟩, name.span)
  let (getter, setter) := if n.kind == .getAccessor then (n, other) else (other, n)
  guard (getter.accessLevel < setter.accessLevel)
  return (⟨"accessor_visibility", by decide⟩, name.span)

def classPairChecks : List SyntaxCheck :=
  [.fromChoice classPairIssue rfl ⟨"prototype", by decide⟩,
   .fromChoice classPairIssue rfl ⟨"accessor_abstract", by decide⟩,
   .fromChoice classPairIssue rfl ⟨"accessor_visibility", by decide⟩]

private def classPairResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (classPairChecks)).map fun i => i.alternative.val).getD "pass"

example : classPairResult "class C{static prototype:T}" =
    some "prototype" := by decide +kernel
example : classPairResult "class C{static name:T}" =
    some "pass" := by decide +kernel
example : classPairResult "abstract class C{abstract get x():T;set x(v){}}" =
    some "accessor_abstract" := by decide +kernel
example : classPairResult "class C{set x(v){}private get x(){}}" =
    some "accessor_visibility" := by decide +kernel
example : classPairResult "class C{get x(){}private set x(v){}}" =
    some "pass" := by decide +kernel
example : classPairResult "class C{static set x(v){}private get x(){}}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
