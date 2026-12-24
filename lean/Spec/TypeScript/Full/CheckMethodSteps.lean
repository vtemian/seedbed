import Spec.TypeScript.Full.CheckMethod
import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.Methods

abbrev Method := ChoiceAnswer .method_check
abbrev Generator := ChoiceAnswer .generator_check

def badModifiers : List Node → Option Span
  | [] => none
  | first :: rest =>
    if first.kind != .asyncKeyword || !rest.isEmpty then some first.span else none

def objectTail (src : Source) (n : Node) : Method := do
  if let some q := n.atRole "questionToken" then
    return (⟨"optional", by decide⟩, q.span)
  if let some bang := n.atRole "exclamationToken" then
    return (⟨"definite", by decide⟩, bang.span)
  guard (!(n.hasRole "body"))
  return (⟨"missing_body", by decide⟩, ← n.finalCharacter src)

def objectMember (src : Source) (n : Node) : Method :=
  match badModifiers (n.childrenAt "modifiers") with
  | some span => some (⟨"object_modifiers", by decide⟩, span)
  | none => objectTail src n

theorem object_eq (src : Source) (n : Node) :
    objectMethodIssue src n = objectMember src n := by
  unfold objectMethodIssue objectMember objectTail
  cases n.childrenAt "modifiers" with
  | nil => rfl
  | cons first rest =>
    simp only [badModifiers]
    cases (first.kind != .asyncKeyword || !rest.isEmpty) <;> rfl

def classMember (src : Source) (n : Node) : Method := do
  let key ← n.atRole "name"
  if n.hasRole "asteriskToken" && key.identifierIs src "constructor" then
    return (⟨"generator_name", by decide⟩, key.span)
  guard (n.hasModifier .abstractKeyword && n.hasRole "body")
  return (⟨"abstract_body", by decide⟩, key.span)

def memberOf (src : Source) (n : Node) (owner : Kind) : Method :=
  if owner == .objectLiteralExpression then objectMember src n
  else if owner.classLike then classMember src n else none

private def originalMember (src : Source) (n : Node) (k : Kind) : Method := do
  if k == .objectLiteralExpression then
    objectMethodIssue src n
  else
    guard k.classLike
    classMember src n

private theorem member_eq (src : Source) (n : Node) (k : Kind) :
    originalMember src n k = memberOf src n k := by
  rw [originalMember, memberOf, object_eq]
  cases k == .objectLiteralExpression <;> cases k.classLike <;> rfl

def owner (v : Visit) : Option Node := v.path.head?.map Ancestor.parent

theorem method_eq (env : CheckEnv) (v : Visit) :
    methodIssue env v =
      if v.node.kind == .methodDeclaration then
        (owner v).bind fun enclosing => memberOf env.src v.node enclosing.kind
      else none := by
  change (do
    guard (v.node.kind == Kind.methodDeclaration)
    let a ← v.path.head?
    originalMember env.src v.node a.parent.kind) = _
  unfold owner
  cases v.node.kind == .methodDeclaration with
  | false => rfl
  | true =>
    cases v.path.head? with
    | none => rfl
    | some a => exact member_eq env.src v.node a.parent.kind

def eligible (k : Kind) : Bool :=
  [Kind.functionDeclaration, .functionExpression, .methodDeclaration].contains k

def inObject (v : Visit) : Bool :=
  (owner v).any fun p => p.kind == .objectLiteralExpression

def starIssue (n : Node) (anchor : Span) : Generator :=
  if n.flags.ambient then some (⟨"ambient", by decide⟩, anchor)
  else if n.hasRole "body" then none else some (⟨"missing_body", by decide⟩, anchor)

def afterStar (v : Visit) (reported : Bool) (anchor : Span) : Generator :=
  if reported && inObject v then none else starIssue v.node anchor

private theorem object_report (env : CheckEnv) (v : Visit) (yes : inObject v = true) :
    (methodIssue env v).isSome =
      (v.node.kind == .methodDeclaration && (objectMethodIssue env.src v.node).isSome) := by
  rw [method_eq]
  unfold inObject at yes
  cases h : owner v with
  | none => rw [h] at yes; cases yes
  | some p =>
    rw [h] at yes
    change (p.kind == .objectLiteralExpression) = true at yes
    cases v.node.kind == .methodDeclaration
    · rfl
    · simp only [memberOf, yes, object_eq, Option.bind_some, ↓reduceIte, Bool.true_and]

private def originalStar (env : CheckEnv) (v : Visit) (anchor : Span) : Generator := do
  if v.path.head?.any (·.parent.kind == .objectLiteralExpression) then
    guard (v.node.kind != .methodDeclaration || (objectMethodIssue env.src v.node).isNone)
  if v.node.flags.ambient then return (⟨"ambient", by decide⟩, anchor)
  guard (!(v.node.hasRole "body"))
  return (⟨"missing_body", by decide⟩, anchor)

private theorem after_eq (env : CheckEnv) (v : Visit) (anchor : Span) :
    originalStar env v anchor = afterStar v (methodIssue env v).isSome anchor := by
  have obj : v.path.head?.any (·.parent.kind == .objectLiteralExpression) = inObject v := by
    unfold inObject owner
    cases v.path.head? <;> rfl
  rw [originalStar, afterStar, obj]
  unfold starIssue
  cases ho : inObject v with
  | false =>
    rw [Bool.and_false]
    cases v.node.flags.ambient <;> cases v.node.hasRole "body" <;> rfl
  | true =>
    rw [object_report env v ho]
    rcases Bool.eq_false_or_eq_true (v.node.kind == Kind.methodDeclaration) with h | h <;>
      cases objectMethodIssue env.src v.node <;>
      simp only [bne, h, ↓reduceIte] <;>
      first | rfl | (cases v.node.flags.ambient <;> cases v.node.hasRole "body" <;> rfl)

theorem generator_eq (env : CheckEnv) (v : Visit) :
    generatorIssue env v =
      if eligible v.node.kind then
        (v.node.atRole "asteriskToken").bind fun star =>
          afterStar v (methodIssue env v).isSome star.span
      else none := by
  change (do
    guard (eligible v.node.kind)
    let star ← v.node.atRole "asteriskToken"
    originalStar env v star.span) = _
  cases eligible v.node.kind with
  | false => rfl
  | true =>
    cases v.node.atRole "asteriskToken" with
    | none => rfl
    | some star => exact after_eq env v star.span

end Spec.TypeScript.Full.Methods
