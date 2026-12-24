import Spec.TypeScript.Full.CheckGeneric
import Spec.TypeScript.Full.CheckOperandRun

namespace Spec.TypeScript.Full.Generics

abbrev Answer := Option (Alternative .generic_parameter × Span)

def reserved (units : List Nat) : Bool :=
  ["any", "unknown", "never", "number", "bigint", "boolean", "string", "symbol",
    "void", "object", "undefined"].any fun w => units == Initial.ascii w

theorem reserved_eq (src : Source) (n : Node) :
    reservedTypeName src n = (n.decodedName src).any reserved := rfl

def variance (k : Kind) : Bool :=
  !k.classLike && k != .interfaceDeclaration && k != .typeAliasDeclaration

def modifier (owner : Kind) (prior : List Kind) (m : Node) : Answer := do
  let k := m.kind
  if k == .constKeyword then
    if !owner.signature && !owner.classLike then return (⟨"constant", by decide⟩, m.span)
  else
    if k != .inKeyword && k != .outKeyword then return (⟨"modifier", by decide⟩, m.span)
    if variance owner then return (⟨"variance", by decide⟩, m.span)
    if prior.contains k then return (⟨"repeated", by decide⟩, m.span)
    if k == .inKeyword && prior.contains .outKeyword then return (⟨"order", by decide⟩, m.span)
  none

theorem modifiers_next (owner : Kind) (prior : List Kind) (m : Node) (rest : List Node) :
    genericModifiers owner prior (m :: rest) =
      match modifier owner prior m with
      | none => genericModifiers owner (m.kind :: prior) rest
      | some x => some x := by
  rw [genericModifiers, modifier, variance]
  dsimp only
  repeat' first | rfl | split

def siblingKey (src : Source) (n : Node) : Option (List Nat) :=
  (n.atRole "name").bind (Node.decodedName src)

def matchesKey (src : Source) (key : Option (List Nat)) (n : Node) : Bool :=
  key.any fun units => siblingKey src n == some units

structure Totals where
  defaulted : Bool
  duplicate : Bool

def empty : Totals := ⟨false, false⟩

def add (src : Source) (key : Option (List Nat)) (st : Totals) (n : Node) : Totals :=
  ⟨st.defaulted || n.hasRole "default", st.duplicate || matchesKey src key n⟩

def before (src : Source) (key : Option (List Nat)) (start : Nat)
    (st : Totals) (xs : List Node) : Totals :=
  let prior := xs.takeWhile (·.span.start < start)
  ⟨st.defaulted || prior.any (·.hasRole "default"), st.duplicate || prior.any (matchesKey src key)⟩

theorem before_nil (src : Source) (key : Option (List Nat)) (p : Nat) (st : Totals) :
    before src key p st [] = st := by
  simp [before]

theorem before_next (src : Source) (key : Option (List Nat)) (p : Nat) (st : Totals)
    (n : Node) (xs : List Node) :
    before src key p st (n :: xs) =
      if n.span.start < p then before src key p (add src key st n) xs else st := by
  by_cases lt : n.span.start < p <;> simp [before, lt, add, Bool.or_assoc]

def finish (n key : Node) (st : Totals) : Answer := do
  if !(n.hasRole "default") && st.defaulted then return (⟨"required", by decide⟩, n.span)
  guard st.duplicate
  return (⟨"duplicate", by decide⟩, key.span)

def tail (env : CheckEnv) (a : Ancestor) (p key : Node) : Answer := do
  if reservedTypeName env.src key then return (⟨"reserved", by decide⟩, key.span)
  if let some expr := p.atRole "expression" then
    return (⟨"constraint", by decide⟩, ← OperandCheck.tokenAt env expr.span.start)
  guard (a.role == "typeParameters")
  finish p key (before env.src (key.decodedName env.src) p.span.start empty
    (a.parent.childrenAt "typeParameters"))

def inspect (env : CheckEnv) (a : Ancestor) (p : Node) : Answer := do
  if let some issue := genericModifiers a.parent.kind [] (p.childrenAt "modifiers") then
    return issue
  tail env a p (← p.atRole "name")

private theorem absent_key (src : Source) (xs : List Node) :
    xs.any (matchesKey src none) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.any_cons, ih]; rfl

theorem classifier (env : CheckEnv) (v : Visit) :
    genericIssue env v = if v.node.kind = .typeParameter then
      v.path.head?.bind fun a => inspect env a v.node else none := by
  obtain ⟨p, path⟩ := v
  cases path with
  | nil => by_cases hp : p.kind = .typeParameter <;> simp [genericIssue, hp]
  | cons a rest =>
    by_cases hp : p.kind = .typeParameter
    · simp only [genericIssue, hp, beq_self_eq_true, List.head?_cons,
        show guard True = some () from rfl, Option.bind_eq_bind, Option.bind_some,
        ↓reduceIte, inspect]
      cases genericModifiers a.parent.kind [] (p.childrenAt "modifiers") with
      | some => rfl
      | none =>
        cases p.atRole "name" with
        | none => rfl
        | some key =>
          simp only [Option.bind_some, tail]
          cases reservedTypeName env.src key with
          | true => rfl
          | false =>
            cases p.atRole "expression" with
            | some expr =>
              simp only [OperandCheck.tokenAt]
              cases Initial.scan env.src expr.span.start .normal env.kind.mode <;> rfl
            | none =>
              by_cases hr : a.role = "typeParameters"
              · simp only [hr, beq_self_eq_true, finish, before, empty, Bool.false_or,
                  show guard True = some () from rfl, Option.bind_some]
                split
                · rfl
                · cases key.decodedName env.src with
                  | some => rfl
                  | none => rw [absent_key]; rfl
              · simp only [beq_eq_false_iff_ne.mpr hr]; rfl
    · simp [genericIssue, hp, guard]

end Spec.TypeScript.Full.Generics
