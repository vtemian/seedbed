import Spec.TypeScript.Full.CheckWriteRun

namespace Spec.TypeScript.Full.WriteCheck

inductive Route
  | binary | unary | loop | skip | spread | shorthand | property | stop

def route : Kind → Route
  | .binaryExpression => .binary
  | .prefixUnaryExpression | .postfixUnaryExpression => .unary
  | .forInStatement | .forOfStatement => .loop
  | .arrayLiteralExpression | .parenthesizedExpression | .spreadElement | .nonNullExpression => .skip
  | .spreadAssignment => .spread
  | .shorthandPropertyAssignment => .shorthand
  | .propertyAssignment => .property
  | _ => .stop

inductive Step
  | answer (hit : Bool)
  | next (needObject : Bool)

def action (a : Ancestor) : Step :=
  match route a.parent.kind with
  | .binary => .answer (a.role == "left" && symbol .any a.parent)
  | .unary => .answer a.parent.writesOperand
  | .loop => .answer (a.role == "initializer")
  | .skip => .next false
  | .spread => .next true
  | .shorthand => if a.role == "name" then .next true else .answer false
  | .property => if a.role == "name" then .answer false else .next true
  | .stop => .answer false

def remaining (needObject : Bool) (xs : List Ancestor) : Bool :=
  if needObject then
    match xs with
    | [] => false
    | obj :: rest => obj.parent.kind == .objectLiteralExpression && assignmentPath rest
  else assignmentPath xs

def run (xs : List Ancestor) : Step → Bool
  | .answer hit => hit
  | .next needObject => remaining needObject xs

theorem advance (a : Ancestor) (xs : List Ancestor) :
    remaining false (a :: xs) = run xs (action a) := by
  change assignmentPath (a :: xs) = _
  rw [assignmentPath.eq_def, action]
  dsimp only
  generalize he : a.parent.kind = k
  cases k <;> first
  | rfl
  | rw [assignment, he]; rfl
  | (cases xs with
      | nil => cases a.role == "name" <;> rfl
      | cons obj rest =>
        simp only [route, run, remaining]
        cases a.role == "name" <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          cases obj.parent.kind == .objectLiteralExpression <;> rfl)

theorem required (a : Ancestor) (xs : List Ancestor) :
    remaining true (a :: xs) =
      if a.parent.kind == .objectLiteralExpression then remaining false xs else false := by
  simp only [remaining]
  cases a.parent.kind == .objectLiteralExpression <;> rfl

end Spec.TypeScript.Full.WriteCheck
