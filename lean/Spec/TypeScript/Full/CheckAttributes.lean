import Spec.TypeScript.Full.CheckDialect

namespace Spec.TypeScript.Full.AttributeCheck

abbrev Problem := Option (Bool × Span)

def result (src : Source) (n : Node) : Problem :=
  if n.kind == .jsxAttributes then attributeProblem src [] (n.childrenAt "properties") else none

def select (duplicate : Bool) (p : Problem) : Option Span := do
  let (flag, span) ← p
  guard (flag == duplicate)
  return span

theorem selected (duplicate : Bool) (env : CheckEnv) (v : Visit) :
    select duplicate (result env.src v.node) = attributeCheck duplicate env v := by
  unfold result attributeCheck select
  cases (v.node.kind == .jsxAttributes) <;> rfl

theorem namespaced {n : Node} (src : Source) (yes : n.kind = .jsxNamespacedName) :
    ∃ a b, n.atRole "namespace" = some a ∧ n.atRole "name" = some b ∧
      jsxNameKey src n = a.span.bytes src ++ 58 :: b.span.bytes src := by
  obtain ⟨s, k, fs, f⟩ := n
  change k = .jsxNamespacedName at yes
  subst k
  cases fs with | child a more =>
    cases more with | child b tail =>
      cases tail
      exact ⟨a, b, rfl, rfl, rfl⟩

theorem ordinary {n : Node} (src : Source) (ne : n.kind ≠ .jsxNamespacedName) :
    jsxNameKey src n = n.span.bytes src := by
  obtain ⟨_, k, fs, _⟩ := n
  change k ≠ .jsxNamespacedName at ne
  cases k <;> first | contradiction | rfl

def emptyExpr (n : Node) : Option Span :=
  if n.kind == .jsxExpression && (n.atRole "expression").isNone then some n.span else none

structure Entry where
  key : Source
  span : Span
  empty : Option Span

def read (src : Source) (n : Node) : Option Entry :=
  if n.kind == .jsxAttribute then
    (n.atRole "name").map fun key =>
      ⟨jsxNameKey src key, key.span, (n.atRole "initializer").bind emptyExpr⟩
  else none

theorem «attribute» {n : Node} (yes : n.kind = .jsxAttribute) :
    ∃ key, n.atRole "name" = some key := by
  obtain ⟨s, k, fs, f⟩ := n
  change k = .jsxAttribute at yes
  subst k
  cases fs with | child a more =>
    cases more with | optional b tail =>
      cases tail
      exact ⟨a, rfl⟩

def continueWith (src : Source) (seen : List Source) (tail : List Node) : Option Entry → Problem
  | none => attributeProblem src seen tail
  | some e => if seen.contains e.key then some (true, e.span)
    else match e.empty with
      | some span => some (false, span)
      | none => attributeProblem src (e.key :: seen) tail

theorem step (src : Source) (seen : List Source) (n : Node) (tail : List Node) :
    attributeProblem src seen (n :: tail) = continueWith src seen tail (read src n) := by
  by_cases yes : n.kind = .jsxAttribute
  · obtain ⟨s, k, fs, f⟩ := n
    change k = .jsxAttribute at yes
    subst k
    cases fs with | child key more =>
      cases more with | optional b rest =>
        cases rest
        cases b with
        | none => rfl
        | some init =>
          obtain ⟨_, k, body, _⟩ := init
          cases k <;> try rfl
          case jsxExpression =>
            cases body with | optional dots rest =>
              cases rest with | optional expr last =>
                cases last
                cases dots <;> cases expr <;> rfl
  · simp only [read, beq_iff_eq, yes, ↓reduceIte, continueWith]
    obtain ⟨_, k, fs, _⟩ := n
    change k ≠ .jsxAttribute at yes
    cases k <;> first | contradiction | rfl

end Spec.TypeScript.Full.AttributeCheck
