import Spec.TypeScript.Full.CheckLoopRank
import Spec.TypeScript.Full.CheckOperandRun
import Spec.TypeScript.Full.CheckAbruptRun

namespace Spec.TypeScript.Full.LoopCheck

def enabled (n : Node) : Bool := n.kind.iterationBinding && !n.flags.ambient

def initial (n : Node) : Option Node := do
  guard (enabled n)
  n.atRole "initializer"

def declarations (n : Node) : Option (List Node) := do
  let init ← initial n
  guard (init.kind == .variableDeclarationList)
  return init.childrenAt "declarations"

def second (env : CheckEnv) (xs : Option (List Node)) : Option Span := do
  let decls ← xs
  let n ← decls[1]?
  OperandCheck.tokenAt env n.span.start

def field (isType : Bool) (xs : Option (List Node)) : Option Span := do
  let some [d] := xs | none
  if isType then guard ((d.atRole "initializer").isNone && (d.atRole "type").isSome)
  else guard ((d.atRole "initializer").isSome)
  return (← d.atRole "name").span

theorem multiple_run (env : CheckEnv) (v : Visit) :
    multiple.run env v = second env (declarations v.node) := rfl

private theorem forbidden (isType : Bool) (xs : Option (List Node)) :
    (do
      let [d] ← xs | none
      if isType then guard ((d.atRole "initializer").isNone && (d.atRole "type").isSome)
      else guard ((d.atRole "initializer").isSome)
      return (← d.atRole "name").span) = field isType xs := by
  rcases xs with _ | (_ | ⟨d, _ | xs⟩) <;> rfl

theorem initialized_run (env : CheckEnv) (v : Visit) :
    initialized.run env v = field false (declarations v.node) :=
  forbidden false (declarations v.node)

theorem annotated_run (env : CheckEnv) (v : Visit) :
    annotated.run env v = field true (declarations v.node) :=
  forbidden true (declarations v.node)

def asyncGuard (n : Node) : Bool := n.kind == .forOfStatement && !n.flags.awaitContext

def asyncResult (src : Source) (n : Node) : Option Span := do
  guard (asyncGuard n)
  let init ← initial n
  guard (init.identifierIs src "async")
  return init.span

theorem async_run (env : CheckEnv) (v : Visit) :
    asyncName.run env v = asyncResult env.src v.node := rfl

def pattern (n : Node) : Option Span := do
  if n.kind == .objectLiteralExpression || n.kind == .arrayLiteralExpression then
    return n.span
  let d ← n.atRole "declarations"
  let key ← d.atRole "name"
  guard key.kind.bindingPattern
  return key.span

def destructure (n : Node) : Option Span := do
  guard (n.kind == .forInStatement)
  let init ← initial n
  pattern init

theorem destructured_run (env : CheckEnv) (v : Visit) :
    destructured.run env v = destructure v.node := rfl

theorem list_off {n : Node} (off : initial n = none) : declarations n = none := by
  rw [declarations, off]
  rfl

theorem list_some {n init : Node} (hit : initial n = some init) :
    declarations n = if init.kind == .variableDeclarationList then
      some (init.childrenAt "declarations") else none := by
  simp only [declarations, hit, Option.bind_eq_bind, Option.bind_some]
  cases init.kind == .variableDeclarationList <;> rfl

end Spec.TypeScript.Full.LoopCheck
