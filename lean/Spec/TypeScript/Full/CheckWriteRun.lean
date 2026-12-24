import Spec.TypeScript.Full.CheckReferenceRun

namespace Spec.TypeScript.Full.WriteCheck

inductive Test
  | any
  | equal
  | compound

def accepts (t : Test) (k : Kind) : Bool :=
  match t with
  | .any => assignmentOps.any (·.kind == k)
  | .equal => k == .equalsToken
  | .compound => assignmentOps.any (·.kind == k) && !(k == .equalsToken)

def symbol (t : Test) (n : Node) : Bool :=
  (n.atRole "operatorToken").any fun op => accepts t op.kind

theorem assignment (n : Node) : n.isAssignment =
    (n.kind == .binaryExpression && symbol .any n) := rfl

theorem simple (n : Node) : n.simpleAssignment =
    (n.kind == .binaryExpression && symbol .equal n) := rfl

theorem compound (n : Node) :
    symbol .compound n = (symbol .any n && !symbol .equal n) := by
  unfold symbol
  cases n.atRole "operatorToken" <;> rfl

def direct (n : Node) (a : Ancestor) : Bool :=
  a.role == "left" && symbol (if n.kind.literalPattern then .compound else .any) a.parent

def nested (a : Ancestor) : Bool :=
  a.parent.kind == .arrayLiteralExpression || a.parent.kind == .spreadElement ||
    (a.parent.kind == .propertyAssignment && a.role == "initializer")

def candidate (k : Kind) : Bool :=
  !k.literalPattern && k != .omittedExpression && k != .spreadElement

def selected (n : Node) : List Ancestor → Bool
  | [] => false
  | a :: rest =>
    if a.parent.kind == .binaryExpression then direct n a
    else nested a && candidate n.kind && !n.simpleAssignment && assignmentPath (a :: rest)

def assign (env : CheckEnv) (v : Visit) (opt : Bool) : Option Span :=
  if selected v.node v.path then ReferenceCheck.check env opt v.node else none

private theorem gates (x y : Bool) :
    (do guard x; guard y) = (guard (x && y) : Option Unit) := by
  cases x <;> cases y <;> rfl

private theorem allowed (n : Node) (a : Ancestor) (rest : List Ancestor) :
    (if a.parent.kind == .binaryExpression then do
      guard (a.role == "left" && a.parent.isAssignment)
      guard (!(a.parent.simpleAssignment && n.kind.literalPattern))
    else do
      guard (nested a)
      guard (!n.kind.literalPattern && !n.simpleAssignment &&
        n.kind != .omittedExpression && n.kind != .spreadElement)
      guard (assignmentPath (a :: rest))) =
      (guard (selected n (a :: rest)) : Option Unit) := by
  rw [assignment, simple a.parent]
  simp only [selected, direct, candidate, gates]
  by_cases on : (a.parent.kind == .binaryExpression) = true
  · simp only [on, ↓reduceIte, Bool.true_and]
    by_cases pat : n.kind.literalPattern = true
    · simp [pat, compound, Bool.and_assoc]
    · simp [pat]
  · simp only [on, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

private theorem assign_run (env : CheckEnv) (v : Visit) (opt : Bool) :
    (do
      let a ← v.path.head?
      if a.parent.kind == .binaryExpression then
        guard (a.role == "left" && a.parent.isAssignment)
        guard (!(a.parent.simpleAssignment && v.node.kind.literalPattern))
      else
        guard (nested a)
        guard (!v.node.kind.literalPattern && !v.node.simpleAssignment &&
          v.node.kind != .omittedExpression && v.node.kind != .spreadElement)
        guard (assignmentPath v.path)
      guard (v.node.badReference opt)
      operandSpan env v.node) = assign env v opt := by
  obtain ⟨n, path⟩ := v
  cases path with
  | nil => rfl
  | cons a rest =>
    have step := congrArg (fun (x : Option Unit) =>
      x.bind fun _ => do guard (n.badReference opt); operandSpan env n) (allowed n a rest)
    simp only [assign, List.head?_cons, Option.bind_eq_bind, Option.bind_some]
    refine Eq.trans ?_ (step.trans ?_)
    · split <;> simp only [Option.bind_eq_bind, Option.bind_assoc]
    · unfold ReferenceCheck.check
      cases selected n (a :: rest) <;> cases n.badReference opt <;> rfl

def update (env : CheckEnv) (n : Node) (opt : Bool) : Option Span :=
  if n.writesOperand then
    (n.atRole "operand").bind (ReferenceCheck.check env opt)
  else none

private theorem update_run (env : CheckEnv) (n : Node) (opt : Bool) :
    (do
      guard n.writesOperand
      let operand ← n.atRole "operand"
      guard (operand.badReference opt)
      operandSpan env operand) = update env n opt := by
  unfold update
  cases n.writesOperand with
  | false => rfl
  | true =>
    cases n.atRole "operand" with
    | none => rfl
    | some child =>
      change (do guard (child.badReference opt); operandSpan env child) =
        ReferenceCheck.check env opt child
      unfold ReferenceCheck.check
      cases child.badReference opt <;> rfl

def invalid := targetChecks[0]'(by decide)
def optional := targetChecks[1]'(by decide)
def badUpdate := targetChecks[2]'(by decide)
def optionalUpdate := targetChecks[3]'(by decide)

theorem invalid_run (env : CheckEnv) (v : Visit) :
    invalid.run env v = assign env v false := assign_run env v false

theorem optional_run (env : CheckEnv) (v : Visit) :
    optional.run env v = assign env v true := assign_run env v true

theorem badUpdate_run (env : CheckEnv) (v : Visit) :
    badUpdate.run env v = update env v.node false := update_run env v.node false

theorem optionalUpdate_run (env : CheckEnv) (v : Visit) :
    optionalUpdate.run env v = update env v.node true := update_run env v.node true

end Spec.TypeScript.Full.WriteCheck
