import Spec.TypeScript.Full.CheckDirectives
import Spec.TypeScript.Full.CheckRoleSlots
import Spec.TypeScript.Full.CheckSegments

namespace Spec.TypeScript.Full.DirectiveCheck

def misplaced := directiveChecks[0]'(by decide)
def statement := directiveChecks[1]'(by decide)

def entries : RankedChecks := [(misplaced, 0), (statement, 1)]

theorem misplaced_index : syntaxChecks[0]? = some misplaced := by
  rw [← List.head?_drop]
  rfl

theorem statement_index : syntaxChecks[1]? = some statement := by
  rw [← List.head?_drop]
  rfl

def segment : CheckSegment where
  entries := entries
  closed := by
    simp only [entries, List.map_cons, List.map_nil, List.filterMap_cons, indexedCheck,
      misplaced_index, statement_index, Option.map_some, List.filterMap_nil]
  stable := by
    intro p mem
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> intro env v issue <;> rfl

inductive Directive
  | missing
  | other
  | strict

def directive (src : Source) (cooked : Bool) (n : Node) : Directive :=
  if n.kind == .expressionStatement then
    match n.atRole "expression" with
    | some value =>
      if value.kind == .stringLiteral then
        if strictText src cooked value.span then .strict else .other
      else .missing
    | none => .missing
  else .missing

def leading (src : Source) (cooked : Bool) : List Node → Option Span
  | [] => none
  | n :: rest =>
    match directive src cooked n with
    | .missing => none
    | .strict => some n.span
    | .other => leading src cooked rest

private theorem prologue_eq (src : Source) (cooked : Bool) (xs : List Node) :
    strictPrologue src cooked xs = leading src cooked xs := by
  induction xs with
  | nil => rfl
  | cons n rest ih =>
    rw [leading]
    by_cases on : n.kind = .expressionStatement
    · obtain ⟨span, k, fs, flags⟩ := n
      cases on
      cases fs with
      | child value tail =>
        cases tail
        have shape : strictPrologue src cooked
            (.mk span .expressionStatement (.child value .nil) flags :: rest) =
              if value.kind != .stringLiteral then none
              else if strictText src cooked value.span then some span
              else strictPrologue src cooked rest := rfl
        rw [shape]
        change _ = match (if value.kind == .stringLiteral then
          if strictText src cooked value.span then Directive.strict else .other else .missing) with
          | .missing => none
          | .strict => some span
          | .other => leading src cooked rest
        rw [ih]
        rw [bne]
        cases value.kind == .stringLiteral <;> cases strictText src cooked value.span <;> rfl
    · rw [directive, beq_eq_false_iff_ne.mpr on]
      obtain ⟨span, k, fs, flags⟩ := n
      change k ≠ .expressionStatement at on
      cases k <;> first | contradiction | rfl

def listed (k : Kind) : Bool := k == .sourceFile || (k == .moduleBlock || k == .block)

theorem span_eq (src : Source) (cooked : Bool) (n : Node) :
    directiveSpan src cooked n =
      if listed n.kind then leading src cooked (n.childrenAt "statements") else none := by
  obtain ⟨span, k, fs, flags⟩ := n
  cases k <;> try rfl
  all_goals
    obtain ⟨vs, found, values⟩ := CheckView.many_at (k := 0) (role := "statements")
      (n := .mk span _ fs flags) rfl
    cases fs with
    | many stmts rest =>
      cases Option.some.inj found
      rw [values]
      exact prologue_eq src cooked vs.values

structure Result where
  parameter : Option Span
  statement : Option Span

def result (env : CheckEnv) (v : Visit) : Result :=
  ⟨misplaced.run env v, DirectiveCheck.statement.run env v⟩

def parameter (src : Source) (n : Node) (path : List Ancestor) (cooked : Bool := true) : Option Span :=
  if nonSimple n then
    path.head?.bind fun a =>
      if a.role == "parameters" then
        if a.parent.kind.callable then
          (a.parent.atRole "body").bind fun body =>
            if (directiveSpan src cooked body).isSome then some n.span else none
        else none
      else none
  else none

def within (path : List Ancestor) : Option Node :=
  path.head?.bind fun block =>
    if block.parent.kind == .block then
      path[1]?.bind fun owner =>
        if owner.role == "body" then
          if owner.parent.kind.callable then
            if (owner.parent.childrenAt "parameters").any nonSimple then some block.parent else none
          else none
        else none
    else none

def placed (src : Source) (n : Node) (path : List Ancestor) : Option Span :=
  (within path).bind fun body =>
    if directiveSpan src true body == some n.span then some n.span else none

def evaluate (src : Source) (v : Visit) : Result :=
  if v.node.kind == .parameter then ⟨parameter src v.node v.path, none⟩
  else if v.node.kind == .expressionStatement then ⟨none, placed src v.node v.path⟩
  else ⟨none, none⟩

private theorem parameter_run (env : CheckEnv) (n : Node) (path : List Ancestor) :
    nonSimpleParameter env ⟨n, path⟩ =
      if n.kind == .parameter then parameter env.src n path else none := by
  rw [nonSimpleParameter, parameter]
  cases n.kind == .parameter <;> cases nonSimple n <;> try rfl
  cases path with
  | nil => rfl
  | cons a outer =>
    dsimp only [List.head?_cons, Option.bind_some, Option.bind_eq_bind]
    cases a.role == "parameters" <;> cases a.parent.kind.callable <;> try rfl
    cases a.parent.atRole "body" with
    | none => rfl
    | some body =>
      dsimp only [Option.bind_some]
      cases (directiveSpan env.src true body).isSome <;> rfl

private theorem statement_run (env : CheckEnv) (n : Node) (path : List Ancestor) :
    directiveStatement env ⟨n, path⟩ =
      if n.kind == .expressionStatement then placed env.src n path else none := by
  rw [directiveStatement, placed, within]
  cases n.kind == .expressionStatement with
  | false => rfl
  | true =>
    match path with
    | [] => rfl
    | [a] =>
      change none = (if a.parent.kind == .block then none else none : Option Node).bind _
      cases a.parent.kind == .block <;> rfl
    | block :: owner :: _ =>
      change (do
        guard (owner.role == "body" && owner.parent.kind.callable && block.parent.kind == .block)
        guard ((owner.parent.childrenAt "parameters").any nonSimple)
        guard (directiveSpan env.src true block.parent == some n.span)
        return n.span : Option Span) =
          (if block.parent.kind == .block then
            if owner.role == "body" then
              if owner.parent.kind.callable then
                if (owner.parent.childrenAt "parameters").any nonSimple then some block.parent
                else none
              else none
            else none
          else none).bind _
      cases block.parent.kind == .block <;> cases owner.role == "body" <;>
        cases owner.parent.kind.callable <;>
        cases (owner.parent.childrenAt "parameters").any nonSimple <;> try rfl
      simp only [↓reduceIte, Option.bind_some]
      cases directiveSpan env.src true block.parent == some n.span <;> rfl

theorem result_eq (env : CheckEnv) (v : Visit) : result env v = evaluate env.src v := by
  obtain ⟨n, path⟩ := v
  have shape : result env ⟨n, path⟩ =
    ⟨nonSimpleParameter env ⟨n, path⟩, directiveStatement env ⟨n, path⟩⟩ := rfl
  rw [shape, parameter_run, statement_run, evaluate]
  by_cases a : n.kind = .parameter
  · simp only [a]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr a]
    cases n.kind == .expressionStatement <;> rfl

end Spec.TypeScript.Full.DirectiveCheck
