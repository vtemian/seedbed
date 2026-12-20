import Proofs.TypeScript.Parser.Parse

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

variable {src : Source} {answer : Reply Node} {r : Outcome tree.Tree}

theorem FileResult.success_iff (h : FileResult src answer r) :
    (∃ t, r = .Ok t) ↔ ∃ v tr, answer = .hit v src.length tr := by
  cases r with
  | Ok t => obtain ⟨_, _, rfl, _⟩ := h; simp
  | Err e => cases e <;> simp [FileResult] at h <;> simp [h]

theorem FileResult.syntax_iff (h : FileResult src answer r) (offset : Nat) :
    (∃ p, r = .Err (.SyntaxError p) ∧ p.val = offset) ↔ answer = .fail (.syntaxError offset) := by
  cases r with
  | Ok t => obtain ⟨_, _, rfl, _⟩ := h; simp
  | Err e => cases e <;> simp [FileResult] at h <;> simp [h]

theorem FileResult.lexical_iff (h : FileResult src answer r) (d : Diagnostic) :
    (∃ e, r = .Err (.Lexical e) ∧ specLexError e = d) ↔ answer = .fail (.lexical d) := by
  cases r with
  | Ok t => obtain ⟨_, _, rfl, _⟩ := h; simp
  | Err e => cases e <;> simp [FileResult] at h <;> simp [h]

theorem FileResult.exhausted_iff (h : FileResult src answer r) :
    r = .Err .Exhausted ↔ answer = .fail .exhausted := by
  cases r with
  | Ok t => obtain ⟨_, _, rfl, _⟩ := h; simp
  | Err e => cases e <;> simp [FileResult] at h <;> simp [h]

end seedbed_typescript.parser.file
