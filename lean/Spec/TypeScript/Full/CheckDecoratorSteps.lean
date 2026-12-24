import Spec.TypeScript.Full.CheckDecoratorSummary
import Spec.TypeScript.Full.CheckOperandRun

namespace Spec.TypeScript.Full.Decorators

abbrev Answer := Option (Alternative .decorator_check × Span)

def allowed (k : Kind) (outer body blocked : Bool) : Bool :=
  if k.classLike then true
  else if !outer then false
  else if k == .propertyDeclaration then !blocked
  else (k.accessor || k == .methodDeclaration) && body

def pointsAtOwner (k : Kind) : Bool :=
  k.accessor || k == .methodDeclaration || k == .propertyDeclaration || k == .parameter

def placement (env : CheckEnv) (d owner : Node) : Answer := do
  let pos := if pointsAtOwner owner.kind then owner.span.start else d.span.start
  let span ← OperandCheck.tokenAt env pos
  if owner.kind == .methodDeclaration && !owner.hasRole "body" then
    return (⟨"overload", by decide⟩, span)
  return (⟨"placement", by decide⟩, span)

def expression (env : CheckEnv) (d : Node) : Answer := do
  let e ← d.atRole "expression"
  guard (e.kind != .parenthesizedExpression && !decoratorChain true e)
  return (⟨"expression", by decide⟩, ← operandSpan env e)

def consistent (env : CheckEnv) (d : Node) (summary : Summary) : Answer := do
  if summary.prior.illegal then return (⟨"placement", by decide⟩, d.span)
  if summary.prior.exported then
    if summary.prior.first.getD false then return (⟨"export_sides", by decide⟩, d.span)
    if summary.later then return (⟨"placement", by decide⟩, d.span)
  expression env d

def inspect (env : CheckEnv) (d owner : Node) (outer : Bool) : Answer :=
  let summary := summarize d.span.start empty (owner.childrenAt "modifiers")
  if allowed owner.kind outer (owner.hasRole "body") summary.restricted then
    consistent env d summary
  else placement env d owner

theorem allowed_eq (p : Nat) (a : Node) (rest : List Ancestor) :
    allowed a.kind (rest.head?.any (·.parent.kind.classLike)) (a.hasRole "body")
      (summarize p empty (a.childrenAt "modifiers")).restricted = canDecorate a rest := by
  rw [property]
  rfl

private theorem first_eq (xs : List Node) :
    (xs.head?.map (·.kind == .decorator)).getD false = xs.head?.any (·.kind == .decorator) := by
  cases xs <;> rfl

theorem classifier (env : CheckEnv) (v : Visit) :
    decoratorIssue env v =
      if v.node.kind == .decorator then
        v.path.head?.bind fun a => inspect env v.node a.parent
          ((v.path.drop 1).head?.any (·.parent.kind.classLike))
      else none := by
  obtain ⟨d, path⟩ := v
  simp only [decoratorIssue]
  cases d.kind == .decorator with
  | false => rfl
  | true =>
    cases path with
    | nil => rfl
    | cons a rest =>
      simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.bind_some, inspect,
        allowed_eq]
      cases canDecorate a.parent rest with
      | false =>
        let start := if pointsAtOwner a.parent.kind then a.parent.span.start else d.span.start
        let overload := a.parent.kind == .methodDeclaration && !a.parent.hasRole "body"
        change (show Answer from do
          let .ok t := Initial.scan env.src start .normal env.kind.mode | none
          if overload then return (⟨"overload", by decide⟩, t.span)
          return (⟨"placement", by decide⟩, t.span)) =
            (show Answer from do
              let span ← OperandCheck.tokenAt env start
              if overload then return (⟨"overload", by decide⟩, span)
              return (⟨"placement", by decide⟩, span))
        unfold OperandCheck.tokenAt
        cases Initial.scan env.src start .normal env.kind.mode <;> rfl
      | true =>
        simp only [consistent, summarize, empty, Bool.false_or, Bool.not_true, ↓reduceIte,
          Option.orElse, first_eq, forbidden, expression]
        rfl

end Spec.TypeScript.Full.Decorators
