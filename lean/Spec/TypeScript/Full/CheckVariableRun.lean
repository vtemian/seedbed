import Spec.TypeScript.Full.CheckVariableRank
import Spec.TypeScript.Full.CheckOperandRun

namespace Spec.TypeScript.Full.VariableCheck

structure Shape where
  empty : Option Span
  trailing : Option Span
  resourceIn : Option Span
  ambientUsing : Option Span
  caseUsing : Option Span

def shapeRuns (env : CheckEnv) (v : Visit) : Shape :=
  ⟨VariableCheck.empty.run env v, VariableCheck.trailing.run env v,
    VariableCheck.resourceIn.run env v, VariableCheck.ambientUsing.run env v,
    VariableCheck.caseUsing.run env v⟩

inductive Fault where
  | loop | ambient | inClause | allowed

def clause (path : List Ancestor) : Bool :=
  (path[1]?.map Ancestor.parent).any fun n => n.kind == .caseClause || n.kind == .defaultClause

def resource : Option DeclarationKind → Bool
  | some kind => kind.resource
  | none => false

def fault (n : Node) (path : List Ancestor) : Fault :=
  if resource n.flags.declarationKind then
    match path.head?.map Ancestor.parent with
    | none => .allowed
    | some owner =>
      if owner.kind == .forInStatement then .loop
      else if owner.kind == .variableStatement && clause path then .inClause
      else if n.flags.ambient then .ambient
      else .allowed
  else .allowed

def blank (xs : Initial.Items Node) : Option Span :=
  if xs.values.isEmpty then some xs.span else none

def comma (xs : Initial.Items Node) : Option Span :=
  if xs.trailingComma then some ⟨xs.span.stop - 1, xs.span.stop⟩ else none

def located (a b : Option Span) (span : Span) : Fault → Shape
  | .loop => ⟨a, b, some span, none, none⟩
  | .ambient => ⟨a, b, none, some span, none⟩
  | .inClause => ⟨a, b, none, none, some span⟩
  | .allowed => ⟨a, b, none, none, none⟩

def shape (v : Visit) : Shape :=
  if v.node.kind == .variableDeclarationList then
    match v.node.itemsAt "declarations" with
    | some xs => located (blank xs) (comma xs) v.node.span (fault v.node v.path)
    | none => ⟨none, none, none, none, none⟩
  else ⟨none, none, none, none, none⟩

theorem declarations (n : Node) (on : n.kind = .variableDeclarationList) :
    ∃ xs, n.itemsAt "declarations" = some xs ∧ ∀ env path,
      listShape false env ⟨n, path⟩ = blank xs ∧ listShape true env ⟨n, path⟩ = comma xs := by
  obtain ⟨s, k, fs, f⟩ := n
  change k = .variableDeclarationList at on
  subst k
  cases fs with
  | many xs rest =>
    cases rest
    refine ⟨xs, rfl, fun env path => ⟨?_, ?_⟩⟩
    · change (do guard xs.values.isEmpty; return xs.span) = blank xs
      unfold blank
      cases xs.values.isEmpty <;> rfl
    · change (do guard xs.trailingComma; return (⟨xs.span.stop - 1, xs.span.stop⟩ : Span)) = comma xs
      unfold comma
      cases xs.trailingComma <;> rfl

private theorem plain (n : Node) (off : n.kind ≠ .variableDeclarationList) (b : Bool)
    (env : CheckEnv) (path : List Ancestor) : listShape b env ⟨n, path⟩ = none := by
  obtain ⟨s, k, fs, f⟩ := n
  change k ≠ .variableDeclarationList at off
  cases k <;> first | contradiction | (unfold listShape; rfl)

private def select (key : Alternative .variable_list) (span : Span)
    (found : Option (Alternative .variable_list)) : Option Span := do
  guard (found == some key)
  return span

private def choice : Fault → Option (Alternative .variable_list)
  | .loop => some ⟨"resource_in", by decide⟩
  | .ambient => some ⟨"ambient_resource", by decide⟩
  | .inClause => some ⟨"case_resource", by decide⟩
  | .allowed => none

private theorem fault_eq (n : Node) (path : List Ancestor)
    (on : n.kind = .variableDeclarationList) :
    resourceList ⟨n, path⟩ = choice (fault n path) := by
  unfold resourceList fault clause resource
  simp only [on, beq_self_eq_true]
  cases n.flags.declarationKind with
  | none => rfl
  | some kind =>
    cases h : kind.resource with
    | false =>
      simp only [guard, h, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rfl
    | true =>
      cases path with
      | nil => simp [h, guard, choice]
      | cons a rest =>
        have next : rest.head?.any
            (fun b => b.parent.kind == .caseClause || b.parent.kind == .defaultClause) =
            ((a :: rest)[1]?.map Ancestor.parent).any
              (fun n => n.kind == .caseClause || n.kind == .defaultClause) := by
          cases rest <;> rfl
        simp only [next, h, guard, ↓reduceIte, List.head?_cons, Option.map_some,
          Option.bind_eq_bind, Option.pure_def, Option.bind_some]
        cases a.parent.kind == .forInStatement <;> cases a.parent.kind == .variableStatement <;>
          cases ((a :: rest)[1]?.map Ancestor.parent).any
            (fun n => n.kind == .caseClause || n.kind == .defaultClause) <;>
          cases n.flags.ambient <;> rfl

theorem shape_eq (env : CheckEnv) (v : Visit) : shapeRuns env v = shape v := by
  have runs : shapeRuns env v = ⟨listShape false env v, listShape true env v,
      select ⟨"resource_in", by decide⟩ v.node.span (resourceList v),
      select ⟨"ambient_resource", by decide⟩ v.node.span (resourceList v),
      select ⟨"case_resource", by decide⟩ v.node.span (resourceList v)⟩ := rfl
  obtain ⟨n, path⟩ := v
  rw [runs, shape]
  dsimp only
  by_cases on : n.kind = .variableDeclarationList
  · obtain ⟨xs, eq, same⟩ := declarations n on
    rw [(same env path).1, (same env path).2, fault_eq n path on, eq, on]
    cases fault n path <;> rfl
  · have off : resourceList ⟨n, path⟩ = none := by
      unfold resourceList
      simp only [beq_eq_false_iff_ne.mpr on]
      rfl
    rw [plain n on, plain n on, off, beq_eq_false_iff_ne.mpr on]
    rfl

end Spec.TypeScript.Full.VariableCheck
