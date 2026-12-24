import Spec.TypeScript.Full.CheckOperatorRank

namespace Spec.TypeScript.Full.OperatorCheck

def symbol (n : Node) (op : Kind) : Bool :=
  (n.atRole "operatorToken").any (·.kind == op)

def isBinary (n : Node) (op : Kind) : Bool :=
  n.kind == .binaryExpression && symbol n op

def right (n : Node) : Option Span := do
  let r ← n.atRole "right"
  guard (isBinary r .ampersandAmpersandToken)
  return r.span

def ungrouped (n : Node) : Option Span := do
  let l ← n.atRole "left"
  if l.kind == .binaryExpression then
    guard (isBinary l .barBarToken || isBinary l .ampersandAmpersandToken)
    return l.span
  right n

def outer (n : Node) : Option Span := do
  guard (isBinary n .barBarToken)
  let l ← n.atRole "left"
  guard (l.kind == .binaryExpression)
  return l.span

def compareParent (v : Visit) : Option Span := do
  let a ← v.path.head?
  if a.parent.kind == .binaryExpression then outer a.parent else ungrouped v.node

private theorem guard_then (b : Bool) (x : Option Span) :
    (do guard b; x) = if b then x else none := by
  cases b <;> rfl

theorem binary_on {n : Node} (h : n.kind = .binaryExpression) (k : Kind) :
    isBinary n k = symbol n k := by simp [isBinary, h]

theorem binary_off {n : Node} (h : n.kind ≠ .binaryExpression) (k : Kind) :
    isBinary n k = false := by simp [isBinary, h]

theorem outer_eq {n : Node} (binary : n.kind = .binaryExpression) :
    outer n = if symbol n .barBarToken then
      (n.atRole "left").bind fun l => if l.kind == .binaryExpression then some l.span else none
    else none := by
  rw [outer, guard_then, binary_on binary]
  cases n.atRole "left" with
  | none => rfl
  | some l =>
    simp only [Option.bind_eq_bind, Option.bind_some, guard_then]
    rfl

theorem right_eq (n : Node) :
    right n = (n.atRole "right").bind fun r =>
      if isBinary r .ampersandAmpersandToken then some r.span else none := by
  rw [right]
  cases n.atRole "right" with
  | none => rfl
  | some r => exact guard_then _ _

theorem ungrouped_eq (n : Node) :
    ungrouped n = (n.atRole "left").bind fun l =>
      if l.kind == .binaryExpression then
        if symbol l .barBarToken || symbol l .ampersandAmpersandToken then some l.span else none
      else right n := by
  rw [ungrouped]
  cases n.atRole "left" with
  | none => rfl
  | some l =>
    simp only [Option.bind_eq_bind, Option.bind_some, beq_iff_eq]
    split
    · rename_i h
      simp only [binary_on h]
      exact guard_then _ _
    · rfl

theorem coalescing_run (env : CheckEnv) (v : Visit) :
    coalescing.run env v = if isBinary v.node .questionQuestionToken then compareParent v
      else none := by
  change (do guard (isBinary v.node .questionQuestionToken); compareParent v) = _
  exact guard_then _ _

def tagged (n : Node) : Option Span :=
  if n.flags.optionalChain || (n.atRole "questionDotToken").isSome then
    (n.atRole "template").map (·.span)
  else none

theorem optionalTag_run (env : CheckEnv) (v : Visit) :
    optionalTag.run env v = if v.node.kind == .taggedTemplateExpression then tagged v.node
      else none := by
  change (do
    guard (v.node.kind == Kind.taggedTemplateExpression)
    guard (v.node.flags.optionalChain || (v.node.atRole "questionDotToken").isSome)
    return (← v.node.atRole "template").span) = _
  rw [guard_then, guard_then, tagged]
  cases v.node.atRole "template" <;> rfl

def outside (path : List Ancestor) : Option Kind :=
  (path.find? (·.parent.kind != .parenthesizedExpression)).map (·.parent.kind)

theorem outside_cons (a : Ancestor) (path : List Ancestor) :
    outside (a :: path) =
      if a.parent.kind == .parenthesizedExpression then outside path else some a.parent.kind := by
  simp only [outside, List.find?_cons, bne]
  cases a.parent.kind == .parenthesizedExpression <;> rfl

def deleted (path : List Ancestor) : Bool :=
  (outside path).any (· == .deleteExpression)

def privateName (n : Node) : Bool :=
  (n.atRole "name").any (·.kind == .privateIdentifier)

def candidate (priv : Bool) (k : Kind) : Bool :=
  (k != .parenthesizedExpression && k != .elementAccessExpression) &&
    ((k == .propertyAccessExpression) == priv)

def deletion (priv : Bool) := if priv then deletePrivate else deleteOperand

def selected (priv : Bool) (env : CheckEnv) (n : Node) : Option Span :=
  if priv && !privateName n then none else operandSpan env n

theorem deletion_run (priv : Bool) (env : CheckEnv) (v : Visit) :
    (deletion priv).run env v =
      if candidate priv v.node.kind then
        if deleted v.path then selected priv env v.node else none
      else none := by
  let k := v.node.kind
  have original : (deletion priv).run env v = (do
      guard (k != .parenthesizedExpression && k != .elementAccessExpression)
      guard ((k == .propertyAccessExpression) == priv)
      let a ← v.path.find? (·.parent.kind != .parenthesizedExpression)
      guard (a.parent.kind == .deleteExpression)
      if priv then guard (privateName v.node)
      operandSpan env v.node) := by cases priv <;> rfl
  rw [original, guard_then, guard_then]
  change _ = if candidate priv k then _ else _
  simp only [candidate, deleted, outside, selected]
  by_cases test : (k != .parenthesizedExpression && k != .elementAccessExpression) = true
  · by_cases prop : ((k == .propertyAccessExpression) == priv) = true
    · simp only [test, prop, ↓reduceIte, Bool.true_and]
      rcases Option.eq_none_or_eq_some (v.path.find? (·.parent.kind != .parenthesizedExpression))
        with entry | ⟨a, entry⟩ <;> simp only [entry]
      · rfl
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.any]
      by_cases parent : a.parent.kind == .deleteExpression
      · cases priv <;> by_cases key : privateName v.node <;> simp [guard, parent, key]
      · simp [guard, parent]
    · simp [test, prop]
  · simp [test]

end Spec.TypeScript.Full.OperatorCheck
