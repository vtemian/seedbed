import Spec.TypeScript.Full.CheckLoop

namespace Spec.TypeScript.Full

def Kind.signature (k : Kind) : Bool :=
  k.callable || [Kind.functionType, .constructorType, .callSignature, .constructSignature,
    .methodSignature].contains k

private def parameterListIssue (xs : Initial.Items Node) : Bool → List Node →
    Option (Alternative .parameter_check × Span)
  | _, [] => none
  | optionalSeen, p :: rest => do
    let name ← p.atRole "name"
    let question := p.atRole "questionToken"
    let initialized := p.hasRole "initializer"
    if let some dots := p.atRole "dotDotDotToken" then
      if !rest.isEmpty then return (⟨"rest_last", by decide⟩, dots.span)
      if let some q := question then return (⟨"rest_optional", by decide⟩, q.span)
      if initialized then return (⟨"rest_initializer", by decide⟩, name.span)
      guard (xs.trailingComma && !p.flags.ambient)
      return (⟨"rest_comma", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)
    if question.isSome && initialized then
      return (⟨"optional_initializer", by decide⟩, name.span)
    if optionalSeen && question.isNone && !initialized then
      return (⟨"required_after_optional", by decide⟩, name.span)
    parameterListIssue xs (optionalSeen || question.isSome) rest

private def bindingOwner : List Ancestor → Option Node
  | a :: b :: rest => do
    guard (a.parent.kind.bindingPattern && b.role == "name")
    if b.parent.kind == .parameter then return (← rest.head?).parent
    guard (b.parent.kind == .bindingElement)
    bindingOwner rest
  | _ => none

private def parameterIssue (_ : CheckEnv) (v : Visit) :
    Option (Alternative .parameter_check × Span) := do
  let n := v.node
  if n.kind.signature then
    let xs ← n.itemsAt "parameters"
    parameterListIssue xs false xs.values
  else if n.kind == .bindingElement then
    guard (n.hasRole "initializer" && !(n.hasRole "propertyName"))
    let owner ← bindingOwner v.path
    guard (owner.kind.signature && !(owner.hasRole "body"))
    return (⟨"bodyless_default", by decide⟩, (← n.atRole "name").span)
  else
    guard (n.kind == .parameter)
    let owner := (← v.path.head?).parent
    guard owner.kind.signature
    if n.hasRole "initializer" then
      guard (!(owner.hasRole "body"))
      return (⟨"bodyless_default", by decide⟩, n.span)
    guard (owner.hasRole "body" && n.hasRole "questionToken")
    guard (← n.atRole "name").kind.bindingPattern
    return (⟨"binding_optional", by decide⟩, n.span)

def parameterChecks : List SyntaxCheck :=
  [.fromChoice parameterIssue rfl ⟨"rest_last", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"rest_comma", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"rest_optional", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"rest_initializer", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"optional_initializer", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"required_after_optional", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"binding_optional", by decide⟩,
   .fromChoice parameterIssue rfl ⟨"bodyless_default", by decide⟩]

private def parameterResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (parameterChecks)).map fun i => i.alternative.val).getD "pass"

example : parameterResult "function f(...x,y){}" =
    some "rest_last" := by decide +kernel
example : parameterResult "function f(...x,){}" =
    some "rest_comma" := by decide +kernel
example : parameterResult "declare function f(...x,):void;" =
    some "pass" := by decide +kernel
example : parameterResult "function f(...x?){}" =
    some "rest_optional" := by decide +kernel
example : parameterResult "function f(...x=[]){}" =
    some "rest_initializer" := by decide +kernel
example : parameterResult "function f(x?=1){}" =
    some "optional_initializer" := by decide +kernel
example : parameterResult "function f(x?,y=0,z){}" =
    some "required_after_optional" := by decide +kernel
example : parameterResult "function f(x=0,z){}" =
    some "pass" := by decide +kernel
example : parameterResult "function f({x}?:T){}" =
    some "binding_optional" := by decide +kernel
example : parameterResult "declare function f({x=1}):void;" =
    some "bodyless_default" := by decide +kernel
example : parameterResult "function f({x=1}){}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
