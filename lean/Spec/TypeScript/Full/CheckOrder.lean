import Spec.TypeScript.Tree

namespace Spec.TypeScript.Full

structure SyntaxIssue where
  rule : Rule
  alternative : Alternative rule
  span : Span
  priority : Nat

abbrev SyntaxIssue.noLater (x y : SyntaxIssue) : Prop :=
  x.span.start < y.span.start ∨ x.span.start = y.span.start ∧ x.priority ≤ y.priority

theorem SyntaxIssue.noLater_trans {x y z : SyntaxIssue}
    (xy : x.noLater y) (yz : y.noLater z) : x.noLater z := by
  unfold SyntaxIssue.noLater at *
  grind

theorem SyntaxIssue.noLater_of_not {x y : SyntaxIssue} (h : ¬ x.noLater y) : y.noLater x := by
  unfold SyntaxIssue.noLater at *
  grind

def firstIssue : List SyntaxIssue → Option SyntaxIssue
  | [] => none
  | x :: xs =>
    match firstIssue xs with
    | none => some x
    | some y => some (if x.noLater y then x else y)

variable {issues : List SyntaxIssue} {issue : SyntaxIssue}

theorem firstIssue_none : firstIssue issues = none ↔ issues = [] := by
  cases issues with
  | nil => simp [firstIssue]
  | cons x xs => cases h : firstIssue xs <;> simp [firstIssue, h]

theorem firstIssue_stable (hit : firstIssue issues = some issue) :
    ∃ before after, issues = before ++ issue :: after ∧
      (∀ x ∈ before, ¬ x.noLater issue) ∧ (∀ x ∈ issues, issue.noLater x) := by
  induction issues generalizing issue with
  | nil => cases hit
  | cons x xs ih =>
    rw [firstIssue] at hit
    cases ht : firstIssue xs with
    | none =>
      rw [ht] at hit
      cases hit
      obtain rfl := firstIssue_none.mp ht
      exact ⟨[], [], rfl, by simp, by simp [SyntaxIssue.noLater]⟩
    | some y =>
      obtain ⟨before, after, shape, earlier, least⟩ := ih ht
      rw [ht] at hit
      change some (if x.noLater y then x else y) = some issue at hit
      split at hit
      next xy =>
        cases hit
        refine ⟨[], xs, rfl, by simp, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr ⟨rfl, Nat.le_refl _⟩
        · exact SyntaxIssue.noLater_trans xy (least z hz)
      next xy =>
        cases hit
        refine ⟨x :: before, after, by simp [shape], ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact xy
          · exact earlier z hz
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact SyntaxIssue.noLater_of_not xy
          · exact least z hz

theorem firstIssue_some (hit : firstIssue issues = some issue) :
    issue ∈ issues ∧ ∀ x ∈ issues, issue.noLater x := by
  obtain ⟨before, after, shape, _, least⟩ := firstIssue_stable hit
  exact ⟨by simp [shape], least⟩

end Spec.TypeScript.Full
