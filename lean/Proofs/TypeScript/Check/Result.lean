import Proofs.TypeScript.Check.Checked
open Aeneas.Std

namespace seedbed_typescript.checked

open Spec.TypeScript Spec.TypeScript.Initial

variable {src : Source} {answer : CheckedReply} {r : core.result.Result tree.Tree CheckedError}

theorem CheckedResult.success_iff (h : CheckedResult src answer r) :
    (∃ t, r = .Ok t) ↔ ∃ v tr, answer = .hit v src.length tr := by
  rcases r with t | (e | e)
  · obtain ⟨_, _, rfl, _⟩ := h
    simp
  all_goals cases e <;> simp [CheckedResult] at h <;> simp [h]

theorem CheckedResult.syntax_iff (h : CheckedResult src answer r) (offset : Nat) :
    (∃ p, r = .Err (.Parse (.SyntaxError p)) ∧ p.val = offset) ↔
      answer = .fail (.syntaxError offset) := by
  rcases r with t | (e | e)
  · obtain ⟨_, _, rfl, _⟩ := h
    simp
  all_goals cases e <;> simp [CheckedResult] at h <;> simp [h]

theorem CheckedResult.lexical_iff (h : CheckedResult src answer r) (d : Diagnostic) :
    (∃ e, r = .Err (.Parse (.Lexical e)) ∧ specLexError e = d) ↔
      answer = .fail (.lexical d) := by
  rcases r with t | (e | e)
  · obtain ⟨_, _, rfl, _⟩ := h
    simp
  all_goals cases e <;> simp [CheckedResult] at h <;> simp [h]

theorem CheckedResult.duplicate_iff (h : CheckedResult src answer r) (offset : Nat) :
    (∃ p, r = .Err (.Check (.DuplicateJsxAttribute p)) ∧ p.val = offset) ↔
      answer = .violation (.duplicateJsxAttribute offset) := by
  rcases r with t | (e | e)
  · obtain ⟨_, _, rfl, _⟩ := h
    simp
  all_goals cases e <;> simp [CheckedResult] at h <;> simp [h]

end seedbed_typescript.checked
