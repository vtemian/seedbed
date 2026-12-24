import Spec.TypeScript.Full.CheckStrict

namespace Spec.TypeScript.Full

private def metaName (env : CheckEnv) (v : Visit) : Option Span := do
  let .mk _ .metaProperty (.token kw _ (.child name .nil)) _ := v.node | none
  let valid := if kw == .kwNew then name.identifierIs env.src "target"
    else name.identifierIs env.src "meta" || name.identifierIs env.src "defer"
  guard (!valid)
  return name.span

private def missingDeferCall (env : CheckEnv) (v : Visit) : Option Span := do
  let .mk s .metaProperty (.token .kwImport _ (.child name .nil)) _ := v.node | none
  guard (name.identifierIs env.src "defer")
  guard (!v.path.head?.any fun a => a.parent.kind == .callExpression && a.role == "expression")
  return ⟨s.stop, s.stop⟩

private def newTarget (env : CheckEnv) (v : Visit) : Option Span := do
  let .mk s .metaProperty (.token .kwNew _ (.child name .nil)) _ := v.node | none
  guard (name.identifierIs env.src "target")
  match nearestContainer false 0 v.path with
  | some .«constructor» | some .functionDeclaration | some .functionExpression => none
  | _ => some s

private def privateConstructor (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .privateIdentifier)
  let span := v.node.span
  guard (replayName env.src (span.start + 1) span.stop == some (Initial.ascii "constructor"))
  return span

def Visit.insideClass (v : Visit) : Bool :=
  v.path.any fun a => a.parent.kind == .classDeclaration || a.parent.kind == .classExpression

private def privatePosition (outside : Bool) (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .privateIdentifier)
  let a ← v.path.head?
  guard (a.role != "name" || a.parent.kind == .propertyAccessExpression)
  if outside then guard (!v.insideClass)
  else
    guard (v.insideClass && a.parent.kind != .forInStatement && a.role != "name")
    guard (!(a.parent.kind == .binaryExpression && a.role == "left" &&
      (a.parent.atRole "operatorToken").any (·.kind == .inKeyword)))
  return v.node.span

def metaChecks : List SyntaxCheck :=
  [⟨.meta_check, ⟨"wrong_name", by decide⟩, rfl, metaName⟩,
   ⟨.meta_check, ⟨"defer_call", by decide⟩, rfl, missingDeferCall⟩,
   ⟨.meta_check, ⟨"new_target", by decide⟩, rfl, newTarget⟩,
   ⟨.private_check, ⟨"constructor", by decide⟩, rfl, privateConstructor⟩,
   ⟨.private_check, ⟨"outside_class", by decide⟩, rfl, privatePosition true⟩,
   ⟨.private_check, ⟨"position", by decide⟩, rfl, privatePosition false⟩]

private def metaResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (metaChecks)).map fun i => i.alternative.val).getD "pass"

example : metaResult "new.typo;" =
    some "wrong_name" := by decide +kernel
example : metaResult "import.defer;" =
    some "defer_call" := by decide +kernel
example : metaResult "import.defer('x');" =
    some "pass" := by decide +kernel
example : metaResult "()=>new.target;" =
    some "new_target" := by decide +kernel
example : metaResult "function f(){return ()=>new.target;}" =
    some "pass" := by decide +kernel
example : metaResult "class C{#constructor;}" =
    some "constructor" := by decide +kernel
example : metaResult "#x in o;" =
    some "outside_class" := by decide +kernel
example : metaResult "class C{f(){return #x;}}" =
    some "position" := by decide +kernel
example : metaResult "class C{f(){return #x in o;}}" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
