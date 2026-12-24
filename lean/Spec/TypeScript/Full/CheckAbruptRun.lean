import Spec.TypeScript.Full.CheckAbruptRank

namespace Spec.TypeScript.Full.AbruptCheck

def word (env : CheckEnv) (start : Nat) (k : TokenKind) : Option Span := do
  let .ok tok := Initial.scan env.src start .normal env.kind.mode | none
  guard (tok.kind == k)
  return tok.span

def defaultRange (env : CheckEnv) (pos : Nat) : Option Span := do
  let kw ← word env pos .kwDefault
  let colon ← word env kw.stop .colon
  return ⟨kw.start, colon.stop⟩

def clause (seen : Bool) (xs : List Node) : Option Node :=
  (xs.filter (·.kind == .defaultClause))[if seen then 0 else 1]?

theorem clause_step (seen : Bool) (n : Node) (ns : List Node) :
    clause seen (n :: ns) = if n.kind == .defaultClause then
      (if seen then some n else clause true ns) else clause seen ns := by
  cases h : n.kind == .defaultClause <;> cases seen <;> simp [clause, h]

private theorem guarded (b : Bool) (x : Option Span) :
    (do guard b; x) = if b then x else none := by
  cases b <;> rfl

private def rawRange (env : CheckEnv) (n : Node) : Option Span := do
  let .ok tok := Initial.scan env.src n.span.start .normal env.kind.mode | none
  guard (tok.kind == .kwDefault)
  let .ok colon := Initial.scan env.src tok.span.stop .normal env.kind.mode | none
  guard (colon.kind == .colon)
  return ⟨tok.span.start, colon.span.stop⟩

private theorem range_eq (env : CheckEnv) (n : Node) :
    rawRange env n = defaultRange env n.span.start := by
  cases read : Initial.scan env.src n.span.start .normal env.kind.mode with
  | error => simp [rawRange, defaultRange, word, read]
  | ok tok =>
    by_cases h : tok.kind = .kwDefault
    · cases second : Initial.scan env.src tok.span.stop .normal env.kind.mode with
      | error => simp [rawRange, defaultRange, word, guard, read, h, second]
      | ok colon =>
        by_cases k : colon.kind = .colon <;>
          simp [rawRange, defaultRange, word, guard, read, h, second, k] <;> rfl
    · simp [rawRange, defaultRange, word, guard, read, h]; rfl

theorem duplicate_run (env : CheckEnv) (v : Visit) :
    duplicate.run env v = if v.node.kind == .caseBlock then
      (clause false (v.node.childrenAt "clauses")).bind (fun n => defaultRange env n.span.start)
      else none := by
  change (do
    guard (v.node.kind == Kind.caseBlock)
    (clause false (v.node.childrenAt "clauses")).bind (rawRange env)) = _
  have eq : rawRange env = fun n => defaultRange env n.span.start := funext (range_eq env)
  rw [guarded, eq]

def missing (n : Node) : Option Span :=
  if n.kind == .identifier && n.span.start == n.span.stop then some n.span else none

theorem lineBreak_run (env : CheckEnv) (v : Visit) :
    lineBreak.run env v = if v.node.kind == .throwStatement && !v.node.flags.ambient then
      (v.node.atRole "expression").bind missing else none := by
  have eq (n : Node) : (do
      guard (n.kind == Kind.identifier && n.span.start == n.span.stop)
      return n.span) = missing n := guarded _ (some n.span)
  change (do
    guard (v.node.kind == Kind.throwStatement && !v.node.flags.ambient)
    let n ← v.node.atRole "expression"
    guard (n.kind == Kind.identifier && n.span.start == n.span.stop)
    return n.span) = _
  rw [guarded, ← funext eq]
  rfl

def boundary (path : List Ancestor) : Option Kind :=
  (path.find? (·.parent.kind.jumpBoundary)).map (·.parent.kind)

theorem boundary_step (a : Ancestor) (path : List Ancestor) :
    boundary (a :: path) =
      if a.parent.kind.jumpBoundary then some a.parent.kind else boundary path := by
  cases h : a.parent.kind.jumpBoundary <;> simp [boundary, List.find?, h]

def returned (container : Option Kind) (env : CheckEnv) (v : Visit) : Option Span := do
  guard (v.node.kind == .returnStatement && !v.node.flags.ambient)
  guard (boundary v.path == container)
  guard (container != some .setAccessor || (v.node.atRole "expression").isSome)
  word env v.node.span.start .kwReturn

theorem outside_run (env : CheckEnv) (v : Visit) :
    outside.run env v = returned none env v := rfl

theorem static_run (env : CheckEnv) (v : Visit) :
    inStatic.run env v = returned (some .classStaticBlockDeclaration) env v := rfl

theorem setter_run (env : CheckEnv) (v : Visit) :
    setter.run env v = returned (some .setAccessor) env v := rfl

theorem returned_on {v : Visit} (active : v.node.kind = .returnStatement)
    (allowed : v.node.flags.ambient = false) (env : CheckEnv) (k : Option Kind) :
    returned k env v =
      if boundary v.path == k && (k != some .setAccessor || (v.node.atRole "expression").isSome)
      then word env v.node.span.start .kwReturn else none := by
  unfold returned
  simp only [active, allowed, beq_self_eq_true, Bool.not_false, Bool.true_and]
  cases boundary v.path == k <;>
    cases k != some .setAccessor || (v.node.atRole "expression").isSome <;> rfl

theorem returned_off {v : Visit}
    (off : v.node.kind ≠ .returnStatement ∨ v.node.flags.ambient = true)
    (env : CheckEnv) (k : Option Kind) : returned k env v = none := by
  rcases off with h | h <;> simp [returned, h, guard]

end Spec.TypeScript.Full.AbruptCheck
