import Spec.TypeScript.Full.CheckParameter

namespace Spec.TypeScript.Full

def Kind.accessor (k : Kind) : Bool :=
  k == .getAccessor || k == .setAccessor

def Kind.visibility (k : Kind) : Bool :=
  k == .publicKeyword || k == .privateKeyword || k == .protectedKeyword

def Node.hasModifier (n : Node) (k : Kind) : Bool :=
  (n.childrenAt "modifiers").any (·.kind == k)

def Node.receiver (src : Source) (p : Node) : Bool :=
  p.kind == .parameter && (p.atRole "name").any fun n =>
    n.identifierIs src "this" || n.identifierIs src "new"

private def receiverIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .receiver_check × Span) := do
  let p := v.node
  guard (p.receiver env.src)
  let owner := (← v.path.head?).parent
  guard owner.kind.signature
  if (← owner.atRole "parameters").span != p.span then
    return (⟨"placement", by decide⟩, p.span)
  match owner.kind with
  | .«constructor» | .constructSignature | .constructorType =>
    return (⟨"constructor", by decide⟩, p.span)
  | .arrowFunction => return (⟨"arrow", by decide⟩, p.span)
  | .getAccessor | .setAccessor => return (⟨"accessor", by decide⟩, p.span)
  | _ => none

private def propertyIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .parameter_property × Span) := do
  let p := v.node
  guard (p.kind == .parameter)
  guard ((p.childrenAt "modifiers").any fun m =>
    m.kind.visibility || m.kind == .readonlyKeyword || m.kind == .overrideKeyword)
  let owner := (← v.path.head?).parent
  guard owner.kind.signature
  let name ← p.atRole "name"
  if name.kind.bindingPattern then return (⟨"pattern", by decide⟩, p.span)
  if p.hasRole "dotDotDotToken" then return (⟨"rest", by decide⟩, p.span)
  if owner.kind != .«constructor» || !(owner.hasRole "body") then
    return (⟨"owner", by decide⟩, p.span)
  guard (name.identifierIs env.src "constructor")
  return (⟨"name", by decide⟩, name.span)

def receiverChecks : List SyntaxCheck :=
  [.fromChoice receiverIssue rfl ⟨"placement", by decide⟩,
   .fromChoice receiverIssue rfl ⟨"constructor", by decide⟩,
   .fromChoice receiverIssue rfl ⟨"arrow", by decide⟩,
   .fromChoice receiverIssue rfl ⟨"accessor", by decide⟩,
   .fromChoice propertyIssue rfl ⟨"owner", by decide⟩,
   .fromChoice propertyIssue rfl ⟨"name", by decide⟩,
   .fromChoice propertyIssue rfl ⟨"pattern", by decide⟩,
   .fromChoice propertyIssue rfl ⟨"rest", by decide⟩]

private def receiverResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (receiverChecks)).map fun i => i.alternative.val).getD "pass"

example : receiverResult "function f(x,this:T){}" =
    some "placement" := by decide +kernel
example : receiverResult "function f(this:T,x){}" =
    some "pass" := by decide +kernel
example : receiverResult "type F=new(this:T)=>T" =
    some "constructor" := by decide +kernel
example : receiverResult "(this:T)=>0" =
    some "arrow" := by decide +kernel
example : receiverResult "class C{get x(this:T){return 1}}" =
    some "accessor" := by decide +kernel
example : receiverResult "function f(public x:T){}" =
    some "owner" := by decide +kernel
example : receiverResult "class C{constructor(public constructor:T){}}" =
    some "name" := by decide +kernel
example : receiverResult "class C{constructor(readonly {x}:T){}}" =
    some "pattern" := by decide +kernel
example : receiverResult "class C{constructor(public ...x:T[]){}}" =
    some "rest" := by decide +kernel
example : receiverResult "class C{constructor(public readonly x:T){}}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
