import Spec.TypeScript.Full.CheckReceiver

namespace Spec.TypeScript.Full

def Kind.classLike (k : Kind) : Bool :=
  k == .classDeclaration || k == .classExpression

def Node.finalCharacter (src : Source) (n : Node) : Option Span := do
  let stop := n.span.stop
  let width ← [1, 2, 3, 4].find? fun w =>
    match sourceCharacter src (stop - w) with
    | .scalar _ next => next == stop
    | _ => false
  return ⟨stop - width, stop⟩

private def accessorIssue (env : CheckEnv) (v : Visit) :
    Option (Alternative .accessor_check × Span) := do
  let n := v.node
  guard n.kind.accessor
  let owner := (← v.path.head?).parent.kind
  let name ← n.atRole "name"
  if owner.classLike && name.identifierIs env.src "constructor" then
    return (⟨"constructor_name", by decide⟩, name.span)
  let abstractMember := n.hasModifier .abstractKeyword
  if !n.flags.ambient && !abstractMember && !(n.hasRole "body") &&
      owner != .interfaceDeclaration && owner != .typeLiteral then
    return (⟨"missing_body", by decide⟩, ← n.finalCharacter env.src)
  if abstractMember && n.hasRole "body" then
    return (⟨"abstract_body", by decide⟩, name.span)
  if (n.itemsAt "typeParameters").isSome then
    return (⟨"type_parameters", by decide⟩, name.span)
  let params := n.childrenAt "parameters"
  let expected := if n.kind == .getAccessor then 0 else 1
  let receiver := params.length == expected + 1 &&
    params.head?.any (fun p => (p.atRole "name").any (·.identifierIs env.src "this"))
  if !receiver && params.length != expected then
    if n.kind == .getAccessor then return (⟨"getter_arity", by decide⟩, name.span)
    return (⟨"setter_arity", by decide⟩, name.span)
  guard (n.kind == .setAccessor)
  if n.hasRole "type" then return (⟨"setter_return", by decide⟩, name.span)
  let p ← params.getLast?
  if let some dots := p.atRole "dotDotDotToken" then
    return (⟨"setter_rest", by decide⟩, dots.span)
  if let some q := p.atRole "questionToken" then
    return (⟨"setter_optional", by decide⟩, q.span)
  guard (p.hasRole "initializer")
  return (⟨"setter_default", by decide⟩, name.span)

private def constructorIssue (_ : CheckEnv) (v : Visit) :
    Option (Alternative .constructor_check × Span) := do
  let n := v.node
  guard (n.kind == .«constructor»)
  if let some xs := n.itemsAt "typeParameters" then
    let start := (xs.values.head?.map fun p => p.span.start).getD xs.span.start
    return (⟨"type_parameters", by decide⟩, ⟨start, xs.span.stop⟩)
  return (⟨"return_type", by decide⟩, (← n.atRole "type").span)

def accessorChecks : List SyntaxCheck :=
  [.fromChoice accessorIssue rfl ⟨"type_parameters", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"getter_arity", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"setter_arity", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"setter_return", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"setter_rest", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"setter_optional", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"setter_default", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"missing_body", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"abstract_body", by decide⟩,
   .fromChoice accessorIssue rfl ⟨"constructor_name", by decide⟩,
   .fromChoice constructorIssue rfl ⟨"type_parameters", by decide⟩,
   .fromChoice constructorIssue rfl ⟨"return_type", by decide⟩]

private def accessorResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (accessorChecks)).map fun i => i.alternative.val).getD "pass"

example : accessorResult "class C{get x<T>(){}}" =
    some "type_parameters" := by decide +kernel
example : accessorResult "({get x(v){}})" =
    some "getter_arity" := by decide +kernel
example : accessorResult "class C{set x(){}}" =
    some "setter_arity" := by decide +kernel
example : accessorResult "class C{set x(v):T{}}" =
    some "setter_return" := by decide +kernel
example : accessorResult "class C{set x(...v){}}" =
    some "setter_rest" := by decide +kernel
example : accessorResult "class C{set x(v?){}}" =
    some "setter_optional" := by decide +kernel
example : accessorResult "class C{set x(v=1){}}" =
    some "setter_default" := by decide +kernel
example : accessorResult "class C{get x():T;}" =
    some "missing_body" := by decide +kernel
example : accessorResult "interface C{get x():T;set x(v:T)}" =
    some "pass" := by decide +kernel
example : accessorResult "abstract class C{abstract get x(){}}" =
    some "abstract_body" := by decide +kernel
example : accessorResult "class C{get constructor(){}}" =
    some "constructor_name" := by decide +kernel
example : accessorResult "class C{constructor<T>(){}}" =
    some "type_parameters" := by decide +kernel
example : accessorResult "class C{constructor():T{}}" =
    some "return_type" := by decide +kernel
example : accessorResult "class C{get x(){return 0}set x(v){}}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
