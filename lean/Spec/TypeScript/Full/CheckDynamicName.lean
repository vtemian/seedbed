import Spec.TypeScript.Full.CheckField
import Spec.TypeScript.Full.CheckHeritage

namespace Spec.TypeScript.Full

inductive NameUse where
  | enumMember | property | method
  deriving DecidableEq

def Kind.nameUse : Kind → Option NameUse
  | .enumMember => some .enumMember
  | .propertyDeclaration | .propertySignature => some .property
  | .methodDeclaration | .methodSignature => some .method
  | _ => none

def Kind.literalKey (k : Kind) : Bool :=
  k == .stringLiteral || k == .noSubstitutionTemplateLiteral || k == .numericLiteral

def Node.signedNumber : Node → Bool
  | .mk _ .prefixUnaryExpression (.token op _ (.child n .nil)) _ =>
    (op == .plus || op == .minus) && n.kind == .numericLiteral
  | _ => false

def Node.nameable (e : Node) : Bool :=
  e.kind.literalKey || e.signedNumber || e.entityNameExpression

def memberLabel (n : Node) (use : NameUse) (owner : Kind) : Option (Alternative .dynamic_name) :=
  if owner == .interfaceDeclaration then some ⟨"interface_member", by decide⟩
  else if owner == .typeLiteral then some ⟨"type_member", by decide⟩
  else if !owner.classLike then none
  else if use == .property then some ⟨"class_field", by decide⟩
  else if n.flags.ambient then some ⟨"ambient_method", by decide⟩
  else if n.hasRole "body" then none
  else some ⟨"overload", by decide⟩

def dynamicNameIssue (_ : CheckEnv) (v : Visit) :
    Option (Alternative .dynamic_name × Span) := do
  let use ← v.node.kind.nameUse
  let key ← v.node.atRole "name"
  guard (key.kind == .computedPropertyName)
  let expr ← key.atRole "expression"
  if use == .enumMember then
    guard (!expr.kind.literalKey)
    return (⟨"enum_member", by decide⟩, key.span)
  guard (!expr.nameable && !(use == .property && key.mappedPropertyName))
  return (← memberLabel v.node use (← v.path.head?).parent.kind, key.span)

def dynamicNameChecks : List SyntaxCheck :=
  [.fromChoice dynamicNameIssue rfl ⟨"enum_member", by decide⟩,
   .fromChoice dynamicNameIssue rfl ⟨"class_field", by decide⟩,
   .fromChoice dynamicNameIssue rfl ⟨"interface_member", by decide⟩,
   .fromChoice dynamicNameIssue rfl ⟨"type_member", by decide⟩,
   .fromChoice dynamicNameIssue rfl ⟨"ambient_method", by decide⟩,
   .fromChoice dynamicNameIssue rfl ⟨"overload", by decide⟩]

private def dynamicNameResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith dynamicNameChecks).map fun i => i.alternative.val).getD "pass"

example : dynamicNameResult "enum E{[k]}" = some "enum_member" := by decide +kernel
example : dynamicNameResult "enum E{['k']}" = some "pass" := by decide +kernel
example : dynamicNameResult "class C{[f()]=1}" = some "class_field" := by decide +kernel
example : dynamicNameResult "class C{[-1]=1;[a.b]=2}" = some "pass" := by decide +kernel
example : dynamicNameResult "class C{[f()](){}}" = some "pass" := by decide +kernel
example : dynamicNameResult "class C{[f()]():T}" = some "overload" := by decide +kernel
example : dynamicNameResult "declare class C{[f()]():T}" = some "ambient_method" := by
  decide +kernel
example : dynamicNameResult "interface I{[f()]:T}" = some "interface_member" := by
  decide +kernel
example : dynamicNameResult "interface I{[k in T]:U}" = some "pass" := by decide +kernel
example : dynamicNameResult "type X={[f()]():T}" = some "type_member" := by decide +kernel
example : dynamicNameResult "({[f()]:1})" = some "pass" := by decide +kernel

end Spec.TypeScript.Full
