import Spec.TypeScript.Full.CheckStrict

namespace Spec.TypeScript.Full

private def binaryOperatorIs (n : Node) (op : Kind) : Bool :=
  n.kind == .binaryExpression && (n.atRole "operatorToken").any (·.kind == op)

private def coalescing (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (binaryOperatorIs v.node .questionQuestionToken)
  let a ← v.path.head?
  if a.parent.kind == .binaryExpression then
    guard (binaryOperatorIs a.parent .barBarToken)
    let left ← a.parent.atRole "left"
    guard (left.kind == .binaryExpression)
    return left.span
  let left ← v.node.atRole "left"
  if left.kind == .binaryExpression then
    guard (binaryOperatorIs left .barBarToken || binaryOperatorIs left .ampersandAmpersandToken)
    return left.span
  let right ← v.node.atRole "right"
  guard (binaryOperatorIs right .ampersandAmpersandToken)
  return right.span

private def optionalTag (_ : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .taggedTemplateExpression)
  guard (v.node.flags.optionalChain || (v.node.atRole "questionDotToken").isSome)
  return (← v.node.atRole "template").span

def operandSpan (env : CheckEnv) (n : Node) : Option Span := do
  let tokenAt : Nat → Option Span := fun pos => do
    let .ok t := Initial.scan env.src pos .normal env.kind.mode | none
    return t.span
  match n.kind with
  | .functionExpression | .classExpression =>
    if let some name := n.atRole "name" then return name.span
    tokenAt n.span.start
  | .yieldExpression => tokenAt n.span.start
  | .satisfiesExpression => tokenAt (← n.atRole "expression").span.stop
  | .arrowFunction =>
    let body ← n.atRole "body"
    if body.kind != .block then return n.span
    let start := (← n.atRole "equalsGreaterThanToken").span.stop
    let stop := (List.range' start (body.span.stop - start)).find? fun pos =>
      (lineTerminator env.src pos).isSome
    return ⟨n.span.start, stop.getD n.span.stop⟩
  | _ => return n.span

private def deleteOperand (isPrivate : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  let n := v.node
  guard (n.kind != .parenthesizedExpression && n.kind != .elementAccessExpression)
  guard ((n.kind == .propertyAccessExpression) == isPrivate)
  let a ← v.path.find? (·.parent.kind != .parenthesizedExpression)
  guard (a.parent.kind == .deleteExpression)
  if isPrivate then guard ((n.atRole "name").any (·.kind == .privateIdentifier))
  operandSpan env n

def operatorChecks : List SyntaxCheck :=
  [⟨.operator_check, ⟨"coalescing", by decide⟩, rfl, coalescing⟩,
   ⟨.operator_check, ⟨"optional_tag", by decide⟩, rfl, optionalTag⟩,
   ⟨.operator_check, ⟨"delete_operand", by decide⟩, rfl, deleteOperand false⟩,
   ⟨.operator_check, ⟨"delete_private", by decide⟩, rfl, deleteOperand true⟩]

private def operatorResult (text : String) : Option (String × Span) := do
  let .ok file := parseFile (Initial.ascii text) .ts | none
  let some i := file.checkWith operatorChecks | return ("pass", ⟨0, 0⟩)
  return (i.alternative.val, i.span)

example : operatorResult "a??b||c;" = some ("coalescing", ⟨0, 4⟩) := by decide +kernel
example : operatorResult "a||b??c;" = some ("coalescing", ⟨0, 4⟩) := by decide +kernel
example : operatorResult "a??b&&c;" = some ("coalescing", ⟨3, 7⟩) := by decide +kernel
example : operatorResult "a+b??c&&d;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : operatorResult "x=a||b??c;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : operatorResult "(a??b)||c;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : operatorResult "a?.b`x`;" = some ("optional_tag", ⟨4, 7⟩) := by decide +kernel
example : operatorResult "a?.`x`;" = some ("optional_tag", ⟨3, 6⟩) := by decide +kernel
example : operatorResult "(a?.b)`x`;" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : operatorResult "delete ((x));" = some ("delete_operand", ⟨9, 10⟩) := by decide +kernel
example : operatorResult "delete (o.#x);" = some ("delete_private", ⟨8, 12⟩) := by decide +kernel
example : operatorResult "delete (o?.x);" = some ("pass", ⟨0, 0⟩) := by decide +kernel
example : operatorResult "delete o[x];" = some ("pass", ⟨0, 0⟩) := by decide +kernel

end Spec.TypeScript.Full
