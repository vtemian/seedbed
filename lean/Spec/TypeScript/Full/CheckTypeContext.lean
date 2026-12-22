import Spec.TypeScript.Full.CheckField

namespace Spec.TypeScript.Full

private def firstMemberSpan (env : CheckEnv) (owner : Node) : Option Span := do
  let member ← owner.atRole "members"
  match member.kind with
  | .propertyDeclaration | .propertySignature | .methodDeclaration | .getAccessor | .setAccessor =>
    return (← member.atRole "name").span
  | .«constructor» =>
    let start := ((member.itemsAt "modifiers").map fun xs => xs.span.stop).getD member.span.start
    let .ok t := Initial.scan env.src start .normal env.kind.mode | none
    return ⟨member.span.start, t.span.stop⟩
  | _ => return member.span

private def typeContextIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .type_context × Span) := do
  match v.node.kind with
  | .mappedType => return (⟨"mapped_member", by decide⟩, ← firstMemberSpan env v.node)
  | .propertySignature | .propertyDeclaration =>
    guard (← v.node.atRole "name").mappedPropertyName
    let owner := (← v.path.head?).parent
    guard (owner.kind != .mappedType)
    return (⟨"mapped_property", by decide⟩, ← firstMemberSpan env owner)
  | .inferType =>
    guard (!v.path.any fun a => a.parent.kind == .conditionalType && a.role == "extendsType")
    return (⟨"infer", by decide⟩, v.node.span)
  | _ => none

def typeContextChecks : List SyntaxCheck :=
  [.fromChoice typeContextIssue rfl ⟨"mapped_member", by decide⟩,
   .fromChoice typeContextIssue rfl ⟨"mapped_property", by decide⟩,
   .fromChoice typeContextIssue rfl ⟨"infer", by decide⟩]

private def typeContextResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (typeContextChecks)).map fun i => i.alternative.val).getD "pass"

example : typeContextResult "type A={[K in T]:U;x:V}" =
    some "mapped_member" := by decide +kernel
example : typeContextResult "interface I{[K in T]:U}" =
    some "mapped_property" := by decide +kernel
example : typeContextResult "type A={[K in T]:U}" =
    some "pass" := by decide +kernel
example : typeContextResult "type A=infer U" =
    some "infer" := by decide +kernel
example : typeContextResult "type A=T extends (infer U)[]?U:T" =
    some "pass" := by decide +kernel
example : typeContextResult "type A=T extends U?infer V:T" =
    some "infer" := by decide +kernel

end Spec.TypeScript.Full
