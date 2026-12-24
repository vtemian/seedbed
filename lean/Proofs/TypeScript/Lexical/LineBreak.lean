import Proofs.TypeScript.Lexical.Token
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.token.Token

theorem preceding_line_break_loop_spec (t : token.Token) (i : Usize) :
    preceding_line_break_loop t i ⦃ r =>
      r = ((t.leading.val.drop i.val).map specTrivia).any Spec.TypeScript.Trivia.hasLineBreak ⦄ := by
  unfold preceding_line_break_loop
  dsimp only
  split
  · have hi : i.val < t.leading.val.length := by scalar_tac
    step as ⟨x, hx⟩
    rw [List.drop_eq_getElem_cons hi, ← hx, List.map_cons, List.any_cons]
    apply WP.spec_bind (Pₘ := fun b => b = (specTrivia x).hasLineBreak)
    · cases hk : x.kind <;> simp [specTrivia, Spec.TypeScript.Trivia.hasLineBreak, hk, specTriviaKind]
    rintro _ rfl
    cases (specTrivia x).hasLineBreak
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨j, hj⟩
      rw [← hj]
      exact preceding_line_break_loop_spec t j
    · simp
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by t.leading.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem preceding_line_break_spec (t : token.Token) :
    t.preceding_line_break ⦃ r => r = (specToken t).precedingLineBreak ⦄ := by
  simpa [preceding_line_break, specToken, Spec.TypeScript.Token.precedingLineBreak] using
    preceding_line_break_loop_spec t 0#usize

end seedbed_typescript.token.Token
