import Spec.TypeScript.Full.CheckOperator

namespace Spec.TypeScript.Full.OperandCheck

def firstBreak (src : Source) (start stop : Nat) : Option Nat :=
  (List.range' start (stop - start)).find? fun pos => (lineTerminator src pos).isSome

theorem firstBreak_next (src : Source) {start stop : Nat} (lt : start < stop) :
    firstBreak src start stop =
      if (lineTerminator src start).isSome then some start else firstBreak src (start + 1) stop := by
  rw [firstBreak, show stop - start = (stop - (start + 1)) + 1 by grind, List.range'_succ,
    List.find?_cons]
  cases (lineTerminator src start).isSome <;> rfl

theorem firstBreak_end (src : Source) {start stop : Nat} (le : stop ≤ start) :
    firstBreak src start stop = none := by
  rw [firstBreak, Nat.sub_eq_zero_of_le le]
  rfl

def tokenAt (env : CheckEnv) (pos : Nat) : Option Span := do
  let .ok t := Initial.scan env.src pos .normal env.kind.mode | none
  return t.span

def named (env : CheckEnv) (n : Node) : Option Span :=
  match n.atRole "name" with
  | some id => some id.span
  | none => tokenAt env n.span.start

def satisfiesAt (env : CheckEnv) (n : Node) : Option Span := do
  tokenAt env (← n.atRole "expression").span.stop

def arrow (src : Source) (n : Node) : Option Span := do
  let body ← n.atRole "body"
  if body.kind != .block then return n.span
  let marker ← n.atRole "equalsGreaterThanToken"
  let stop := firstBreak src marker.span.stop body.span.stop
  return ⟨n.span.start, stop.getD n.span.stop⟩

inductive Route where
  | function | klass | yieldValue | satisfies | arrow | whole

def route : Kind → Route
  | .functionExpression => .function
  | .classExpression => .klass
  | .yieldExpression => .yieldValue
  | .satisfiesExpression => .satisfies
  | .arrowFunction => .arrow
  | _ => .whole

def read (env : CheckEnv) (n : Node) : Route → Option Span
  | .function | .klass => named env n
  | .yieldValue => tokenAt env n.span.start
  | .satisfies => satisfiesAt env n
  | .arrow => arrow env.src n
  | .whole => some n.span

theorem operandSpan_eq (env : CheckEnv) (n : Node) :
    operandSpan env n = read env n (route n.kind) := by
  unfold operandSpan
  generalize n.kind = k
  cases k <;> first | rfl | simp only [route, read, named]; cases n.atRole "name" <;> rfl

def Layout (k : Kind) : Route → Prop
  | .function => k = .functionExpression
  | .klass => k = .classExpression
  | .yieldValue => k = .yieldExpression
  | .satisfies => k = .satisfiesExpression
  | .arrow => k = .arrowFunction
  | .whole => True

theorem route_layout (k : Kind) : Layout k (route k) := by
  cases k <;> first | exact True.intro | rfl

end Spec.TypeScript.Full.OperandCheck
