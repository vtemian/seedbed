import Spec.TypeScript.Full.CheckLoopRank

namespace Spec.TypeScript.Full.ReferenceCheck

def wrapped : Kind → Bool
  | .parenthesizedExpression | .nonNullExpression | .asExpression | .satisfiesExpression
  | .typeAssertionExpression => true
  | _ => false

private theorem wrapper_kind {k : Kind} (h : wrapped k = true) :
    k = .parenthesizedExpression ∨ k = .nonNullExpression ∨ k = .asExpression ∨
    k = .satisfiesExpression ∨ k = .typeAssertionExpression := by
  cases k <;> first | contradiction | simp

theorem descend (n : Node) (h : wrapped n.kind = true) :
    ∃ m, n.atRole "expression" = some m ∧ n.referenceBase = m.referenceBase ∧
      sizeOf m < sizeOf n := by
  have found : ∃ m, n.atRole "expression" = some m ∧ n.referenceBase = m.referenceBase := by
    obtain ⟨s, k, fs, f⟩ := n
    change wrapped k = true at h
    rcases wrapper_kind h with rfl | rfl | rfl | rfl | rfl <;>
      cases fs with
      | child x rest =>
        cases rest <;>
          first
          | exact ⟨x, rfl, rfl⟩
          | rename_i y tail
            cases tail
            exact ⟨y, rfl, rfl⟩
  obtain ⟨m, hm, eq⟩ := found
  refine ⟨m, hm, eq, ?_⟩
  unfold Node.atRole at hm
  obtain ⟨⟨k, v⟩, got, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact Node.role_lt (key := k) (List.mem_of_find?_eq_some got)

theorem stop (n : Node) (h : wrapped n.kind = false) : n.referenceBase = n := by
  obtain ⟨s, k, fs, f⟩ := n
  change wrapped k = false at h
  cases k <;> first | rfl | contradiction

def access : Kind → Bool
  | .identifier | .propertyAccessExpression | .elementAccessExpression => true
  | _ => false

theorem bad (opt : Bool) (n : Node) :
    n.badReference opt =
      if access n.referenceBase.kind then opt && n.referenceBase.flags.optionalChain
      else !opt := by
  simp only [Node.badReference]
  cases n.referenceBase.kind <;> rfl

def check (env : CheckEnv) (opt : Bool) (n : Node) : Option Span :=
  if n.badReference opt then operandSpan env n else none

end Spec.TypeScript.Full.ReferenceCheck

namespace Spec.TypeScript.Full.LoopCheck

def expression (k : Kind) : Bool := k != .variableDeclarationList && !k.literalPattern

def target (env : CheckEnv) (v : Visit) (opt : Bool) : Option Span :=
  if v.node.kind.iterationBinding then
    (v.node.atRole "initializer").bind fun n =>
      if expression n.kind then ReferenceCheck.check env opt n else none
  else none

private theorem resolve (env : CheckEnv) (v : Visit) (opt : Bool) :
    (do
      guard v.node.kind.iterationBinding
      let n ← v.node.atRole "initializer"
      guard (expression n.kind)
      guard (n.badReference opt)
      operandSpan env n) = target env v opt := by
  unfold target
  cases v.node.kind.iterationBinding with
  | false => rfl
  | true =>
    cases v.node.atRole "initializer" with
    | none => rfl
    | some n =>
      change (do guard (expression n.kind); guard (n.badReference opt); operandSpan env n) =
        if expression n.kind then ReferenceCheck.check env opt n else none
      unfold ReferenceCheck.check
      cases expression n.kind <;> cases n.badReference opt <;> rfl

theorem invalid_run (env : CheckEnv) (v : Visit) :
    invalid.run env v = target env v false := resolve env v false

theorem optional_run (env : CheckEnv) (v : Visit) :
    optional.run env v = target env v true := resolve env v true

end Spec.TypeScript.Full.LoopCheck
