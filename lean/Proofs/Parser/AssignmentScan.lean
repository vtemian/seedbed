import Proofs.Parser.AssignmentBoundary
import Proofs.Parser.Step
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem assignment_marker_spec (k : token.TokenKind) (chain : Bool) :
    statement.assignment_marker k chain ⦃ b => b = AssignmentBoundary.marker chain k ⦄ := by
  unfold statement.assignment_marker
  cases chain <;> cases k <;> simp [AssignmentBoundary.marker]

theorem newline_iff (k : token.TokenKind) :
    token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq k .Newline ⦃ b => b = true ↔ k = .Newline ⦄ := by
  cases k <;> simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, token.TokenKind.read_discriminant]

theorem no_assignment_marker_loop_spec (s : Parser) (pos : Usize) (chain : Bool) (i : Usize)
    (hp : pos.val ≤ i.val) :
    statement.no_assignment_marker_loop s pos chain i ⦃ b =>
      b = true → AssignmentBoundary.Clear chain (specToks s.tokens) i.val ⦄ := by
  unfold statement.no_assignment_marker_loop
  dsimp only
  split
  · have hi : i.val < s.tokens.val.length := by scalar_tac
    step as ⟨d, hd⟩
    split
    · simp
    · step as ⟨t, ht⟩
      have hk : Spec.kindAt (specToks s.tokens) i.val = some t.kind := by
        rw [kindAt_specToks]
        simp [hi, ht]
      step with newline_iff t.kind as ⟨b, hb⟩
      split
      · rename_i h
        have hnew := hb.mp h
        rw [hnew] at hk
        simp only [WP.spec_ok, true_implies]
        refine ⟨i.val, hk, Nat.le_refl _, ?_⟩
        intro q hlo hhi k he
        rw [Nat.le_antisymm hhi hlo, hk] at he
        rw [← Option.some.inj he]
        rfl
      · step with assignment_marker_spec t.kind chain as ⟨m, hm⟩
        split
        · simp
        · rename_i h
          have hd : AssignmentBoundary.marker chain t.kind = false := by simpa [hm] using h
          step as ⟨j, hj⟩
          step with no_assignment_marker_loop_spec s pos chain j (by scalar_tac) as ⟨v, hv⟩
          rename_i hv'
          obtain ⟨stop, he, hj', hmk⟩ := hv hv'
          refine ⟨stop, he, by scalar_tac, ?_⟩
          intro q hlo hhi k hq
          by_cases eq : q = i.val
          · rw [eq, hk] at hq
            rw [← Option.some.inj hq]
            exact hd
          · exact hmk q (by scalar_tac) hhi k hq
  · simp
termination_by Usize.max - i.val
decreasing_by scalar_decr_tac

@[step]
theorem no_assignment_marker_spec {chain : Bool} (s : Parser) (pos x : Usize) :
    statement.no_assignment_marker s pos x chain ⦃ b =>
      b = true → AssignmentBoundary.Clear chain (specToks s.tokens) pos.val ⦄ := by
  unfold statement.no_assignment_marker
  split
  · simp
  · exact no_assignment_marker_loop_spec s pos chain pos (Nat.le_refl _)

end seedbed_python.parser
