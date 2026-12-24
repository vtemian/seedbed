import Spec.TypeScript.Full.CheckClassPair

namespace Spec.TypeScript.Full.SourceKey

inductive Spelling where
  | raw
  | scalar
  | privateName
  | identifier
  | quoted
  | template

def value (src : Source) (span : Span) : Spelling → Option (List Nat)
  | .raw => some (span.bytes src)
  | .scalar => replayName src span.start span.stop
  | .privateName => replayName src (span.start + 1) span.stop
  | .identifier => (replayName src span.start span.stop).map (·.flatMap utf16)
  | .quoted => (replayStringLiteral src span).map StringLiteral.value
  | .template => (replayTemplateLiteral src span).map (TemplateLiteral.value src)

theorem private_empty {src : Source} {span : Span} (h : span.stop ≤ span.start) :
    value src span .privateName = none := by
  have lt := Nat.lt_succ_of_le h
  rw [value, replayName, dite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt)),
    ite_eq_right (Nat.ne_of_gt lt)]

theorem member_private (src : Source) {n key : Node}
    (found : n.atRole "name" = some key) (tag : key.kind = .privateIdentifier) :
    n.memberKey src = (value src key.span .privateName).map fun xs => (true, xs) := by
  simp only [Node.memberKey, found, Option.bind_eq_bind, Option.bind_some, tag, beq_self_eq_true,
    ↓reduceIte, value]
  cases replayName src (key.span.start + 1) key.span.stop <;> rfl

theorem member_public (src : Source) {n key : Node}
    (found : n.atRole "name" = some key) (tag : key.kind ≠ .privateIdentifier) :
    n.memberKey src = (key.propertyKey src).map fun xs => (false, xs) := by
  have no : (key.kind == .privateIdentifier) = false := by simp [tag]
  simp only [Node.memberKey, found, Option.bind_eq_bind, Option.bind_some, no,
    Bool.false_eq_true, ↓reduceIte]
  cases key.propertyKey src <;> rfl

def leaf : Kind → Option Spelling
  | .identifier => some .identifier
  | .stringLiteral => some .quoted
  | .noSubstitutionTemplateLiteral => some .template
  | _ => none

private theorem leaf_cases {k : Kind} {spelling : Spelling} (h : leaf k = some spelling) :
    (k = .identifier ∧ spelling = .identifier) ∨
    (k = .stringLiteral ∧ spelling = .quoted) ∨
    (k = .noSubstitutionTemplateLiteral ∧ spelling = .template) := by
  unfold leaf at h
  split at h <;> simp_all

theorem leaf_key (src : Source) {n : Node} {spelling : Spelling}
    (supported : leaf n.kind = some spelling) :
    n.propertyKey src = value src n.span spelling := by
  obtain ⟨s, k, fs, f⟩ := n
  change leaf k = some spelling at supported
  rcases leaf_cases supported with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem computed_key (src : Source) {n arg : Node} {spelling : Spelling}
    (tag : n.kind = .computedPropertyName) (found : n.atRole "expression" = some arg)
    (supported : leaf arg.kind = some spelling) (literal : arg.kind ≠ .identifier) :
    n.propertyKey src = value src arg.span spelling := by
  rw [Node.propertyKey, tag]
  simp only [found, Option.bind_some]
  obtain ⟨s, k, fs, f⟩ := arg
  change leaf k = some spelling at supported
  change k ≠ .identifier at literal
  rcases leaf_cases supported with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact False.elim (literal rfl)
  · rfl
  · rfl

end Spec.TypeScript.Full.SourceKey
