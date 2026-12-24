import Spec.TypeScript.Full.CheckDialectRun

namespace Spec.TypeScript.Full.JoinedCheck

private def emit (c : SyntaxCheck) (p : Nat) (s : Option Span) : List SyntaxIssue :=
  (s.map fun span => ⟨c.rule, c.alternative, span, p⟩).toList

private theorem emit_none (c : SyntaxCheck) (p : Nat) : emit c p none = [] := rfl

private theorem single (c : SyntaxCheck) (p : Nat) (s : Option Span) :
    (firstIssue (emit c p s)).toList = emit c p s := by
  cases s <;> rfl

private theorem peel (env : CheckEnv) (v : Visit) (c : SyntaxCheck) (p : Nat)
    (xs : RankedChecks) :
    ((c, p) :: xs).filterMap (SyntaxCheck.issue env v) =
      emit c p (c.run env v) ++ xs.filterMap (SyntaxCheck.issue env v) := by
  cases h : c.run env v <;> simp [emit, List.filterMap_cons, SyntaxCheck.issue, h]

theorem tail_issues (env : CheckEnv) (v : Visit) :
    let hits := (rankedChecks DialectCheck.active).filterMap (SyntaxCheck.issue env v)
    (firstIssue hits).toList = hits := by
  have dup : DialectCheck.duplicate.run env v =
      AttributeCheck.select true (AttributeCheck.result env.src v.node) :=
    (AttributeCheck.selected true env v).symm
  have empty : DialectCheck.empty.run env v =
      AttributeCheck.select false (AttributeCheck.result env.src v.node) :=
    (AttributeCheck.selected false env v).symm
  dsimp only
  rw [DialectCheck.ranked]
  simp only [peel, List.filterMap_nil, EnumCheck.run, dup, empty, DialectCheck.comma_run,
    DialectCheck.assertion_run, DialectCheck.arrow_run, List.append_nil]
  by_cases attr : v.node.kind = .jsxAttributes
  · have off : v.node.kind ≠ .enumMember := by rw [attr]; decide
    rw [EnumCheck.off off]
    rcases AttributeCheck.result env.src v.node with _ | ⟨_ | _, s⟩ <;>
      simp [attr, AttributeCheck.select, emit_none, single]
  have noAttr : AttributeCheck.result env.src v.node = none := by
    simp [AttributeCheck.result, attr]
  rw [noAttr]
  have silent (b : Bool) : AttributeCheck.select b none = none := rfl
  simp only [silent, emit_none, List.nil_append]
  by_cases member : v.node.kind = .enumMember
  · simp [member, emit_none, single]
  rw [EnumCheck.off member]
  by_cases comma : v.node.kind = .jsxExpression
  · simp [comma, emit_none, single]
  by_cases assertion : v.node.kind = .typeAssertionExpression
  · simp [assertion, emit_none, single]
  simp [comma, assertion, emit_none, single]

end Spec.TypeScript.Full.JoinedCheck
