import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

def Node.decodedName (src : Source) (n : Node) : Option (List Nat) := do
  guard (n.kind == .identifier)
  replayName src n.span.start n.span.stop

private def reservedTypeName (src : Source) (n : Node) : Bool :=
  (n.decodedName src).any fun units =>
    ["any", "unknown", "never", "number", "bigint", "boolean", "string", "symbol",
      "void", "object", "undefined"].any fun word => units == Initial.ascii word

private def reservedDeclaration (env : CheckEnv) (v : Visit) :
    Option (Alternative .reserved_type_name × Span) := do
  let k := v.node.kind
  guard (k.classLike || k == .enumDeclaration || k == .interfaceDeclaration ||
    k == .typeAliasDeclaration)
  let name ← v.node.atRole "name"
  guard (reservedTypeName env.src name)
  if k.classLike then return (⟨"class", by decide⟩, name.span)
  if k == .enumDeclaration then return (⟨"enum", by decide⟩, name.span)
  if k == .interfaceDeclaration then return (⟨"interface", by decide⟩, name.span)
  return (⟨"alias", by decide⟩, name.span)

private def genericModifiers (owner : Kind) : List Kind → List Node →
    Option (Alternative .generic_parameter × Span)
  | _, [] => none
  | prior, m :: rest => do
    let k := m.kind
    if k == .constKeyword then
      if !owner.signature && !owner.classLike then return (⟨"constant", by decide⟩, m.span)
    else
      if k != .inKeyword && k != .outKeyword then return (⟨"modifier", by decide⟩, m.span)
      if !owner.classLike && owner != .interfaceDeclaration && owner != .typeAliasDeclaration then
        return (⟨"variance", by decide⟩, m.span)
      if prior.contains k then return (⟨"repeated", by decide⟩, m.span)
      if k == .inKeyword && prior.contains .outKeyword then return (⟨"order", by decide⟩, m.span)
    genericModifiers owner (k :: prior) rest

private def genericIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .generic_parameter × Span) := do
  let p := v.node
  guard (p.kind == .typeParameter)
  let a ← v.path.head?
  if let some issue := genericModifiers a.parent.kind [] (p.childrenAt "modifiers") then
    return issue
  let name ← p.atRole "name"
  if reservedTypeName env.src name then return (⟨"reserved", by decide⟩, name.span)
  if let some expr := p.atRole "expression" then
    let .ok t := Initial.scan env.src expr.span.start .normal env.kind.mode | none
    return (⟨"constraint", by decide⟩, t.span)
  guard (a.role == "typeParameters")
  let prior := (a.parent.childrenAt a.role).takeWhile (·.span.start < p.span.start)
  if !(p.hasRole "default") && prior.any (·.hasRole "default") then
    return (⟨"required", by decide⟩, p.span)
  let key ← name.decodedName env.src
  guard (prior.any (fun n => ((n.atRole "name").bind (Node.decodedName env.src)) == some key))
  return (⟨"duplicate", by decide⟩, name.span)

def genericChecks : List SyntaxCheck :=
  [.fromChoice genericIssue rfl ⟨"required", by decide⟩,
   .fromChoice genericIssue rfl ⟨"constraint", by decide⟩,
   .fromChoice genericIssue rfl ⟨"reserved", by decide⟩,
   .fromChoice genericIssue rfl ⟨"duplicate", by decide⟩,
   .fromChoice genericIssue rfl ⟨"modifier", by decide⟩,
   .fromChoice genericIssue rfl ⟨"variance", by decide⟩,
   .fromChoice genericIssue rfl ⟨"constant", by decide⟩,
   .fromChoice genericIssue rfl ⟨"repeated", by decide⟩,
   .fromChoice genericIssue rfl ⟨"order", by decide⟩,
   .fromChoice reservedDeclaration rfl ⟨"class", by decide⟩,
   .fromChoice reservedDeclaration rfl ⟨"enum", by decide⟩,
   .fromChoice reservedDeclaration rfl ⟨"interface", by decide⟩,
   .fromChoice reservedDeclaration rfl ⟨"alias", by decide⟩]

private def genericResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (genericChecks)).map fun i => i.alternative.val).getD "pass"

example : genericResult "type A<T=string,U> =T" =
    some "required" := by decide +kernel
example : genericResult "type A<T extends +1> =T" =
    some "constraint" := by decide +kernel
example : genericResult "class C<number>{}" =
    some "reserved" := by decide +kernel
example : genericResult "class C<T,T>{}" =
    some "duplicate" := by decide +kernel
example : genericResult "class C<readonly T>{}" =
    some "modifier" := by decide +kernel
example : genericResult "function f<out T>(){}" =
    some "variance" := by decide +kernel
example : genericResult "interface I<const T>{}" =
    some "constant" := by decide +kernel
example : genericResult "class C<out out T>{}" =
    some "repeated" := by decide +kernel
example : genericResult "class C<out in T>{}" =
    some "order" := by decide +kernel
example : genericResult "class C<in out T>{}" =
    some "pass" := by decide +kernel
example : genericResult "function f<const T>(){}" =
    some "pass" := by decide +kernel
example : genericResult "class any{}" =
    some "class" := by decide +kernel
example : genericResult "enum boolean{}" =
    some "enum" := by decide +kernel
example : genericResult "interface string{}" =
    some "interface" := by decide +kernel
example : genericResult "type never=0" =
    some "alias" := by decide +kernel
example : genericResult "type Never=0" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
