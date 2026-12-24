import Spec.TypeScript.Full.CheckJumpRank

namespace Spec.TypeScript.Full.JumpCheck

abbrev Name := List Nat

def key (src : Source) (n : Node) : Option Name :=
  (n.atRole "label").bind fun word => replayName src word.span.start word.span.stop

def matchesKey (src : Source) (label : Option Name) (n : Node) : Bool :=
  label.any fun k => key src n == some k

theorem matchesKey_eq (src : Source) (label : Option Name) (n : Node) :
    matchesKey src label n = (label.isSome && key src n == label) := by
  cases label <;> rfl

inductive Transition where
  | more (loop : Bool)
  | done (fault : Option JumpFault)

def pass (k : Kind) (continuing : Bool) (named : Bool) : Transition :=
  if !named && (k.iteration || (!continuing && k == .switchStatement))
  then .done none else .more k.iteration

def step (src : Source) (continuing : Bool) (label : Option Name)
    (loop : Bool) (n : Node) : Transition :=
  if n.kind.jumpBoundary then .done (some .crossFunction)
  else if n.kind == .labeledStatement then
    if matchesKey src label n then
      if continuing && !loop then .done (some .continueTarget) else .done none
    else .more loop
  else pass n.kind continuing label.isSome

def fallback (continuing named : Bool) : JumpFault :=
  if named then if continuing then .continueTarget else .breakTarget
  else if continuing then .unboundContinue else .unboundBreak

theorem exhausted (src : Source) (continuing : Bool) (label : Option Name) (loop : Bool) :
    findTarget src continuing label loop [] = some (fallback continuing label.isSome) := by
  rw [findTarget]
  cases label.isSome <;> rfl

theorem advance_target (src : Source) (continuing : Bool) (label : Option Name)
    (loop : Bool) (a : Ancestor) (rest : List Ancestor) :
    findTarget src continuing label loop (a :: rest) =
      match step src continuing label loop a.parent with
      | .done fault => fault
      | .more state => findTarget src continuing label state rest := by
  rw [findTarget]
  change (if a.parent.kind.jumpBoundary then some .crossFunction
    else if a.parent.kind == .labeledStatement then
      if label.isSome && key src a.parent == label then
        if continuing && !loop then some .continueTarget else none
      else findTarget src continuing label loop rest
    else if label.isNone && (a.parent.kind.iteration ||
        (!continuing && a.parent.kind == .switchStatement)) then none
    else findTarget src continuing label a.parent.kind.iteration rest) = _
  have noneEq : label.isNone = !label.isSome := by cases label <;> rfl
  rw [step, matchesKey_eq, noneEq]
  by_cases boundary : a.parent.kind.jumpBoundary = true
  · simp only [boundary, ↓reduceIte]
  rw [ite_eq_right boundary, ite_eq_right boundary]
  by_cases labeled : (a.parent.kind == .labeledStatement) = true
  · simp only [labeled, ↓reduceIte]
    cases label.isSome && key src a.parent == label <;>
      cases continuing && !loop <;> rfl
  rw [ite_eq_right labeled, ite_eq_right labeled, pass]
  cases !label.isSome && (a.parent.kind.iteration ||
      (!continuing && a.parent.kind == .switchStatement)) <;> rfl

def trigger (n : Node) : Bool :=
  (n.kind == Kind.continueStatement || n.kind == .breakStatement) && !n.flags.ambient

def fault (src : Source) (v : Visit) : Option JumpFault :=
  if trigger v.node then
    findTarget src (v.node.kind == Kind.continueStatement) (key src v.node) false v.path
  else none

theorem select (want : JumpFault) (env : CheckEnv) (v : Visit) :
    jumpError want env v = if fault env.src v == some want then some v.node.span else none := by
  change (do
    guard (trigger v.node)
    guard (findTarget env.src (v.node.kind == Kind.continueStatement)
      (key env.src v.node) false v.path == some want)
    return v.node.span) = _
  unfold fault
  cases trigger v.node with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases findTarget env.src (v.node.kind == Kind.continueStatement)
      (key env.src v.node) false v.path == some want <;> rfl

end Spec.TypeScript.Full.JumpCheck
