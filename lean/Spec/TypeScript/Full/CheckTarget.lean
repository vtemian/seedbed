import Spec.TypeScript.Full.CheckLoop
import Spec.TypeScript.Full.CheckOperator

namespace Spec.TypeScript.Full

def Kind.literalPattern (k : Kind) : Bool :=
  k == .arrayLiteralExpression || k == .objectLiteralExpression

def Node.referenceBase : Node → Node
  | .mk _ .parenthesizedExpression (.child x .nil) _
  | .mk _ .nonNullExpression (.child x .nil) _
  | .mk _ .asExpression (.child x _) _
  | .mk _ .satisfiesExpression (.child x _) _
  | .mk _ .typeAssertionExpression (.child _ (.child x .nil)) _ => x.referenceBase
  | n => n

def Node.badReference (optional : Bool) (n : Node) : Bool :=
  let target := n.referenceBase
  match target.kind with
  | .identifier | .propertyAccessExpression | .elementAccessExpression =>
    optional && target.flags.optionalChain
  | _ => !optional

def assignmentPath : List Ancestor → Bool
  | [] => false
  | a :: rest =>
    match a.parent.kind with
    | .binaryExpression => a.role == "left" && a.parent.isAssignment
    | .prefixUnaryExpression | .postfixUnaryExpression => a.parent.writesOperand
    | .forInStatement | .forOfStatement => a.role == "initializer"
    | .arrayLiteralExpression | .parenthesizedExpression | .spreadElement | .nonNullExpression =>
      assignmentPath rest
    | .spreadAssignment | .shorthandPropertyAssignment | .propertyAssignment =>
      match rest with
      | [] => false
      | obj :: tail =>
        obj.parent.kind == .objectLiteralExpression &&
        (a.parent.kind == .spreadAssignment ||
          ((a.parent.kind == .shorthandPropertyAssignment) == (a.role == "name"))) &&
        assignmentPath tail
    | _ => false

def Node.simpleAssignment (n : Node) : Bool :=
  n.kind == .binaryExpression && (n.atRole "operatorToken").any (·.kind == .equalsToken)

private def assignmentReference (optional : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  let a ← v.path.head?
  if a.parent.kind == .binaryExpression then
    guard (a.role == "left" && a.parent.isAssignment)
    guard (!(a.parent.simpleAssignment && v.node.kind.literalPattern))
  else
    guard (a.parent.kind == .arrayLiteralExpression || a.parent.kind == .spreadElement ||
      (a.parent.kind == .propertyAssignment && a.role == "initializer"))
    guard (!v.node.kind.literalPattern && !v.node.simpleAssignment &&
      v.node.kind != .omittedExpression && v.node.kind != .spreadElement)
    guard (assignmentPath v.path)
  guard (v.node.badReference optional)
  operandSpan env v.node

private def updateReference (optional : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  guard v.node.writesOperand
  let operand ← v.node.atRole "operand"
  guard (operand.badReference optional)
  operandSpan env operand

private def loopReference (optional : Bool) (env : CheckEnv) (v : Visit) : Option Span := do
  guard v.node.kind.iterationBinding
  let init ← v.node.atRole "initializer"
  guard (init.kind != .variableDeclarationList && !init.kind.literalPattern)
  guard (init.badReference optional)
  operandSpan env init

def targetChecks : List SyntaxCheck :=
  [⟨.assignment_target, ⟨"invalid", by decide⟩, rfl, assignmentReference false⟩,
   ⟨.assignment_target, ⟨"optional", by decide⟩, rfl, assignmentReference true⟩,
   ⟨.update_target, ⟨"invalid", by decide⟩, rfl, updateReference false⟩,
   ⟨.update_target, ⟨"optional", by decide⟩, rfl, updateReference true⟩,
   ⟨.loop_target, ⟨"invalid", by decide⟩, rfl, loopReference false⟩,
   ⟨.loop_target, ⟨"optional", by decide⟩, rfl, loopReference true⟩]

private def targetResult (text : String) (kind : FileKind := .ts) : Option String := do
  let .ok f := parseFile (Initial.ascii text) kind | none
  return ((f.checkWith (targetChecks)).map fun i => i.alternative.val).getD "pass"

example : targetResult "f()=x;" =
    some "invalid" := by decide +kernel
example : targetResult "(x?.y)!=a;" =
    some "pass" := by decide +kernel
example : targetResult "(x?.y)! = a;" =
    some "optional" := by decide +kernel
example : targetResult "(x.y as T)=a;" =
    some "pass" := by decide +kernel
example : targetResult "f()++;" =
    some "invalid" := by decide +kernel
example : targetResult "++x?.y;" =
    some "optional" := by decide +kernel
example : targetResult "for(f() of a);" =
    some "invalid" := by decide +kernel
example : targetResult "for(x?.y in a);" =
    some "optional" := by decide +kernel
example : targetResult "[{x:f()}]=a;" =
    some "invalid" := by decide +kernel
example : targetResult "({x:y=0}=a);" =
    some "pass" := by decide +kernel

end Spec.TypeScript.Full
