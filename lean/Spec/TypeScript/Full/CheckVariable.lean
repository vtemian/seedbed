import Spec.TypeScript.Full.CheckLoop

namespace Spec.TypeScript.Full

def DeclarationKind.resource (kind : DeclarationKind) : Bool :=
  kind == .usingResource || kind == .awaitUsing

private def listShape (trailing : Bool) (_ : CheckEnv) (v : Visit) : Option Span := do
  let .mk _ .variableDeclarationList (.many xs .nil) _ := v.node | none
  if trailing then
    guard xs.trailingComma
    return ⟨xs.span.stop - 1, xs.span.stop⟩
  guard xs.values.isEmpty
  return xs.span

private def resourceList (v : Visit) : Option (Alternative .variable_list) := do
  guard (v.node.kind == .variableDeclarationList)
  let kind ← v.node.flags.declarationKind
  guard kind.resource
  let a :: rest := v.path | none
  if a.parent.kind == .forInStatement then return ⟨"resource_in", by decide⟩
  if a.parent.kind == .variableStatement &&
      rest.head?.any (fun b => b.parent.kind == .caseClause || b.parent.kind == .defaultClause) then
    return ⟨"case_resource", by decide⟩
  guard v.node.flags.ambient
  return ⟨"ambient_resource", by decide⟩

private def resourceError (key : Alternative .variable_list) (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (resourceList v == some key)
  return v.node.span

private def variableIssue (v : Visit) : Option (Alternative .variable_binding × Span) := do
  guard (v.node.kind == .variableDeclaration)
  let a :: b :: _ := v.path | none
  guard (a.parent.kind == .variableDeclarationList)
  let kind ← a.parent.flags.declarationKind
  let name ← v.node.atRole "name"
  let ambient := v.node.flags.ambient || a.parent.flags.ambient
  let initialized := (v.node.atRole "initializer").isSome
  if name.kind.bindingPattern && kind.resource then
    return (⟨"resource_pattern", by decide⟩, name.span)
  if !b.parent.kind.iterationBinding && !ambient && !initialized then
    if name.kind.bindingPattern then return (⟨"destructuring", by decide⟩, name.span)
    if kind == .const || kind.resource then return (⟨"missing_initializer", by decide⟩, name.span)
  let bang ← v.node.atRole "exclamationToken"
  if initialized then return (⟨"definite_initializer", by decide⟩, bang.span)
  if (v.node.atRole "type").isNone then return (⟨"definite_type", by decide⟩, bang.span)
  guard (ambient || b.parent.kind != .variableStatement)
  return (⟨"definite_context", by decide⟩, bang.span)

private def variableError (key : Alternative .variable_binding) (_ : CheckEnv) (v : Visit) :
    Option Span := do
  let (found, span) ← variableIssue v
  guard (found == key)
  return span

private def variableOwner : List Ancestor → Option DeclarationKind
  | a :: b :: rest =>
    if a.role != "name" then none
    else if a.parent.kind == .bindingElement && b.parent.kind.bindingPattern then variableOwner rest
    else if a.parent.kind == .variableDeclaration && b.parent.kind == .variableDeclarationList then
      b.parent.flags.declarationKind
    else none
  | _ => none

private def letName (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.identifierIs env.src "let")
  let kind ← variableOwner v.path
  guard (kind != .var)
  return v.node.span

private def resourceCheck (key : Alternative .variable_list) : SyntaxCheck :=
  ⟨.variable_list, key, rfl, resourceError key⟩

private def bindingCheck (key : Alternative .variable_binding) : SyntaxCheck :=
  ⟨.variable_binding, key, rfl, variableError key⟩

def variableChecks : List SyntaxCheck :=
  [⟨.variable_list, ⟨"empty", by decide⟩, rfl, listShape false⟩,
   ⟨.variable_list, ⟨"trailing_comma", by decide⟩, rfl, listShape true⟩,
   resourceCheck ⟨"resource_in", by decide⟩,
   resourceCheck ⟨"ambient_resource", by decide⟩,
   resourceCheck ⟨"case_resource", by decide⟩,
   bindingCheck ⟨"missing_initializer", by decide⟩,
   bindingCheck ⟨"destructuring", by decide⟩,
   bindingCheck ⟨"resource_pattern", by decide⟩,
   bindingCheck ⟨"definite_initializer", by decide⟩,
   bindingCheck ⟨"definite_type", by decide⟩,
   bindingCheck ⟨"definite_context", by decide⟩,
   ⟨.variable_binding, ⟨"let_name", by decide⟩, rfl, letName⟩]

private def variableResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (variableChecks)).map fun i => i.alternative.val).getD "pass"

example : variableResult "var;" =
    some "empty" := by decide +kernel
example : variableResult "let x,;" =
    some "trailing_comma" := by decide +kernel
example : variableResult "for(using x in xs);" =
    some "resource_in" := by decide +kernel
example : variableResult "using x=r;" .dts =
    some "ambient_resource" := by decide +kernel
example : variableResult "switch(x){case 0:using a=b;}" =
    some "case_resource" := by decide +kernel
example : variableResult "const x;" =
    some "missing_initializer" := by decide +kernel
example : variableResult "let {x};" =
    some "destructuring" := by decide +kernel
example : variableResult "using {x}=y;" =
    some "resource_pattern" := by decide +kernel
example : variableResult "let x!:T=1;" =
    some "definite_initializer" := by decide +kernel
example : variableResult "let x!;" =
    some "definite_type" := by decide +kernel
example : variableResult "declare let x!:T;" =
    some "definite_context" := by decide +kernel
example : variableResult "let {x:let}=y;" =
    some "let_name" := by decide +kernel
example : variableResult "let {let:x}=y;" =
    some "pass" := by decide +kernel
example : variableResult "const x:string=1;" =
    some "pass" := by decide +kernel
example : variableResult "for(const x of y);" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
