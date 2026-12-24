import Spec.TypeScript.Full.CheckSourceKey

namespace Spec.TypeScript.Full.SourceKey

inductive Route where
  | text (mode : Spelling)
  | privateName
  | numeric
  | computed
  | missing

def route : Kind → Route
  | .identifier => .text .identifier
  | .stringLiteral => .text .quoted
  | .noSubstitutionTemplateLiteral => .text .template
  | .privateIdentifier => .privateName
  | .numericLiteral => .numeric
  | .computedPropertyName => .computed
  | _ => .missing

theorem text_key (src : Source) {n : Node} {mode : Spelling}
    (h : route n.kind = .text mode) :
    n.kind ≠ .privateIdentifier ∧ n.propertyKey src = value src n.span mode := by
  constructor
  · intro eq
    rw [eq] at h
    contradiction
  · apply leaf_key
    generalize n.kind = k at h ⊢
    cases k <;> cases h <;> rfl

theorem missing_key (src : Source) {n : Node} (h : route n.kind = .missing) :
    n.kind ≠ .privateIdentifier ∧ n.propertyKey src = none := by
  constructor
  · intro eq
    rw [eq] at h
    contradiction
  · obtain ⟨s, k, fs, f⟩ := n
    change route k = .missing at h
    cases k <;> first | rfl | cases h

theorem private_iff (k : Kind) : route k = .privateName ↔ k = .privateIdentifier := by
  unfold route
  split <;> simp_all

theorem numeric_iff (k : Kind) : route k = .numeric ↔ k = .numericLiteral := by
  unfold route
  split <;> simp_all

theorem computed_iff (k : Kind) : route k = .computed ↔ k = .computedPropertyName := by
  unfold route
  split <;> simp_all

end Spec.TypeScript.Full.SourceKey
