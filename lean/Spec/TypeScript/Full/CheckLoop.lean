import Spec.TypeScript.Full.CheckStrict

namespace Spec.TypeScript.Full

def Kind.iterationBinding (k : Kind) : Bool :=
  k == .forOfStatement || k == .forInStatement

def Kind.bindingPattern (k : Kind) : Bool :=
  k == .arrayBindingPattern || k == .objectBindingPattern

private def loopInit (v : Visit) : Option Node := do
  guard (v.node.kind.iterationBinding && !v.node.flags.ambient)
  v.node.atRole "initializer"

private def loopDeclarations (v : Visit) : Option (List Node) := do
  let init ← loopInit v
  guard (init.kind == .variableDeclarationList)
  return init.childrenAt "declarations"

private def multipleDeclarations (env : CheckEnv) (v : Visit) : Option Span := do
  let decls ← loopDeclarations v
  let second ← decls[1]?
  let .ok t := Initial.scan env.src second.span.start .normal env.kind.mode | none
  return t.span

private def forbiddenField (isType : Bool) (_ : CheckEnv) (v : Visit) : Option Span := do
  let [decl] ← loopDeclarations v | none
  if isType then guard ((decl.atRole "initializer").isNone && (decl.atRole "type").isSome)
  else guard ((decl.atRole "initializer").isSome)
  return (← decl.atRole "name").span

private def forOfAsync (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .forOfStatement && !v.node.flags.awaitContext)
  let init ← loopInit v
  guard (init.identifierIs env.src "async")
  return init.span

private def forAwait (inStatic : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .forOfStatement && !v.node.flags.ambient)
  let keyword ← v.node.atRole "awaitModifier"
  let container := v.path.find? (·.parent.kind.jumpBoundary)
  guard (container.any (fun a => a.parent.kind == .classStaticBlockDeclaration) == inStatic)
  guard (inStatic || (!v.node.flags.awaitContext && !(env.externalModule && v.topLevel)))
  return keyword.span

private def destructuredIn (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .forInStatement)
  let init ← loopInit v
  if init.kind == .objectLiteralExpression || init.kind == .arrayLiteralExpression then
    return init.span
  let decl ← init.atRole "declarations"
  let name ← decl.atRole "name"
  guard name.kind.bindingPattern
  return name.span

def loopChecks : List SyntaxCheck :=
  [⟨.loop_head, ⟨"multiple_declarations", by decide⟩, rfl, multipleDeclarations⟩,
   ⟨.loop_head, ⟨"initializer", by decide⟩, rfl, forbiddenField false⟩,
   ⟨.loop_head, ⟨"annotation", by decide⟩, rfl, forbiddenField true⟩,
   ⟨.loop_head, ⟨"async_name", by decide⟩, rfl, forOfAsync⟩,
   ⟨.loop_head, ⟨"await_context", by decide⟩, rfl, forAwait false⟩,
   ⟨.loop_head, ⟨"static_await", by decide⟩, rfl, forAwait true⟩,
   ⟨.loop_head, ⟨"destructured_in", by decide⟩, rfl, destructuredIn⟩]

private def loopResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (loopChecks)).map fun i => i.alternative.val).getD "pass"

example : loopResult "for(let x,y in a);" =
    some "multiple_declarations" := by decide +kernel
example : loopResult "for(let x=0 of a);" =
    some "initializer" := by decide +kernel
example : loopResult "for(var x:T in a);" =
    some "annotation" := by decide +kernel
example : loopResult "for(async of a);" =
    some "async_name" := by decide +kernel
example : loopResult "for await(x of a);" =
    some "await_context" := by decide +kernel
example : loopResult "class C{static{for await(x of a);}}" =
    some "static_await" := by decide +kernel
example : loopResult "for([x] in a);" =
    some "destructured_in" := by decide +kernel
example : loopResult "for(let [x] of a);" =
    some "pass" := by decide +kernel
example : loopResult "for await(x of a);export {};" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
