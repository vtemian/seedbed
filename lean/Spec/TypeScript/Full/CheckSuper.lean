import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

private def extendsClause : Node → Bool
  | .mk _ .heritageClause (.token keyword _ _) _ => keyword == .kwExtends
  | _ => false

private def hasBase (owner : Node) : Bool :=
  ((owner.childrenAt "heritageClauses").find? extendsClause).any fun clause =>
    (clause.atRole "types").isSome

private def decoratorOwner : Kind → Bool
  | .«constructor» | .propertyDeclaration | .methodDeclaration | .getAccessor | .setAccessor
  | .indexSignature | .classStaticBlockDeclaration | .semicolonClassElement => true
  | _ => false

private def decoratorSkip : List Ancestor → Nat
  | p :: m :: _ =>
    if p.parent.kind == .parameter && decoratorOwner m.parent.kind then 2
    else if decoratorOwner p.parent.kind then 1 else 0
  | _ => 0

private def illegalSuper (call computed : Bool) : Alternative .super_check :=
  if computed then ⟨"computed", by decide⟩
  else if call then ⟨"call", by decide⟩
  else ⟨"member", by decide⟩

private def superMember (call computed : Bool) (member : Node) (path : List Ancestor) :
    Option (Alternative .super_check) := do
  let invalid := some (illegalSuper call computed)
  let some owner := path.head? | invalid
  let ctor := member.kind == .«constructor»
  if call && !ctor then invalid
  else if !call && ctor && (member.childrenAt "modifiers").any (·.kind == .staticKeyword)
    then invalid
  else if owner.parent.kind == .objectLiteralExpression then none
  else if owner.parent.kind != .classDeclaration && owner.parent.kind != .classExpression then invalid
  else if hasBase owner.parent then none
  else some ⟨"base", by decide⟩

private def superPath (call : Bool) : Bool → Nat → List Ancestor → Option (Alternative .super_check)
  | computed, _, [] => some (illegalSuper call computed)
  | computed, skip + 1, _ :: rest => superPath call computed skip rest
  | computed, 0, a :: rest =>
    match a.parent.kind with
    | .computedPropertyName => superPath call true 1 rest
    | .decorator => superPath call computed (decoratorSkip rest) rest
    | .arrowFunction =>
      if call then some (illegalSuper call computed) else superPath call computed 0 rest
    | .functionDeclaration | .functionExpression => some (illegalSuper call computed)
    | .propertyDeclaration | .propertySignature | .methodDeclaration | .methodSignature
    | .«constructor» | .getAccessor | .setAccessor | .classStaticBlockDeclaration =>
      superMember call computed a.parent rest
    | _ => superPath call computed 0 rest

private def superCheck (label : Alternative .super_check) : SyntaxCheck :=
  ⟨.super_check, label, rfl, fun _ v => do
    guard (v.node.kind == .superKeyword)
    let call := v.path.head?.any fun a => a.parent.kind == .callExpression && a.role == "expression"
    let issue ← superPath call false 0 v.path
    guard (issue.val == label.val)
    return v.node.span⟩

def superChecks : List SyntaxCheck :=
  [superCheck ⟨"computed", by decide⟩, superCheck ⟨"call", by decide⟩,
   superCheck ⟨"member", by decide⟩, superCheck ⟨"base", by decide⟩]

private def superResult (text : String) : Option String := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  return ((file.checkWith superChecks).map fun i => i.alternative.val).getD "pass"

example : superResult "class C extends B{[super.x];}" = some "computed" := by decide +kernel
example : superResult "class C extends B{constructor(){()=>super();}}" =
    some "call" := by decide +kernel
example : superResult "super.x;" = some "member" := by decide +kernel
example : superResult "class C implements B{x=super.x;}" = some "base" := by decide +kernel
example : superResult "class C extends B{constructor(){super();}}" = some "pass" := by decide +kernel
example : superResult "class C extends B{x=()=>super.x;}" = some "pass" := by decide +kernel
example : superResult "({m(){super.x;}});" = some "pass" := by decide +kernel
example : superResult "class C extends B{static{super[x];}}" = some "pass" := by decide +kernel

end Spec.TypeScript.Full
