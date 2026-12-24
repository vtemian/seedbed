import Spec.TypeScript.Full.CheckSuite

namespace Spec.TypeScript.Full

def Kind.iteration : Kind → Bool
  | .forStatement | .forInStatement | .forOfStatement | .whileStatement | .doStatement => true
  | _ => false

private def labelValue (src : Source) (n : Node) : Option (List Nat) := do
  let name ← n.atRole "label"
  replayName src name.span.start name.span.stop

def duplicateLabel (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .labeledStatement && !v.node.flags.ambient)
  let name ← labelValue env.src v.node
  let active := v.path.takeWhile fun a => !a.parent.kind.callable
  guard (active.any fun a =>
    a.parent.kind == .labeledStatement && labelValue env.src a.parent == some name)
  return (← v.node.atRole "label").span

inductive JumpFault where
  | unboundBreak | unboundContinue | crossFunction | breakTarget | continueTarget
  deriving DecidableEq

def findTarget (src : Source) (continuing : Bool) (label : Option (List Nat)) :
    Bool → List Ancestor → Option JumpFault
  | _, [] =>
    if label.isSome then some (if continuing then .continueTarget else .breakTarget)
    else some (if continuing then .unboundContinue else .unboundBreak)
  | loop, a :: rest =>
    let k := a.parent.kind
    if k.jumpBoundary then some .crossFunction
    else if k == .labeledStatement then
      if label.isSome && labelValue src a.parent == label then
        if continuing && !loop then some .continueTarget else none
      else findTarget src continuing label loop rest
    else if label.isNone && (k.iteration || (!continuing && k == .switchStatement)) then none
    else findTarget src continuing label k.iteration rest

def jumpError (fault : JumpFault) (env : CheckEnv) (v : Visit) : Option Span := do
  let continuing := v.node.kind == .continueStatement
  guard ((continuing || v.node.kind == .breakStatement) && !v.node.flags.ambient)
  guard (findTarget env.src continuing (labelValue env.src v.node) false v.path == some fault)
  return v.node.span

def jumpChecks : List SyntaxCheck :=
  [⟨.control_flow, ⟨"unbound_break", by decide⟩, rfl, jumpError .unboundBreak⟩,
   ⟨.control_flow, ⟨"unbound_continue", by decide⟩, rfl, jumpError .unboundContinue⟩,
   ⟨.control_flow, ⟨"cross_function", by decide⟩, rfl, jumpError .crossFunction⟩,
   ⟨.labels, ⟨"duplicate", by decide⟩, rfl, duplicateLabel⟩,
   ⟨.labels, ⟨"break_target", by decide⟩, rfl, jumpError .breakTarget⟩,
   ⟨.labels, ⟨"continue_target", by decide⟩, rfl, jumpError .continueTarget⟩]

theorem findTarget_boundary (src : Source) (continuing loop : Bool) (label : Option (List Nat))
    (a : Ancestor) (rest : List Ancestor) (h : a.parent.kind.jumpBoundary = true) :
    findTarget src continuing label loop (a :: rest) = some .crossFunction := by
  simp [findTarget, h]

private def jumpResult (text : String) : Option String := do
  let .ok f := parseFile (Initial.ascii text) .ts | none
  return ((f.checkWith jumpChecks).map fun i => i.alternative.val).getD "pass"

example : jumpResult "x:y:while(v){continue x;}" = some "pass" := by decide +kernel
example : jumpResult "x:{continue x;}" = some "continue_target" := by decide +kernel
example : jumpResult "x:{\\u0078:;}" = some "duplicate" := by decide +kernel
example : jumpResult "while(v){function f(){break;}}" = some "cross_function" := by decide +kernel
example : jumpResult "while(v){break;}break;" = some "unbound_break" := by decide +kernel
example : jumpResult "continue;" = some "unbound_continue" := by decide +kernel
example : jumpResult "break x;" = some "break_target" := by decide +kernel

end Spec.TypeScript.Full
