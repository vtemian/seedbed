import Proofs.Parser.ImportDots
import Proofs.Parser.ImportName
import Proofs.Parser.ImportTargets
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem level_of_ok (count : Usize) (h : count.val ≤ U32.max) :
    import.level_of count ⦃ r => ∃ v : U32, r = .Ok v ∧ v.val = count.val ⦄ := by
  unfold import.level_of
  step*

theorem dotScan_le (toks : List Spec.Tok) :
    ∀ k p c, p ≤ toks.length → (dotScan toks k p c).2 ≤ c + 3 * (toks.length - p) := by
  intro k
  induction k with
  | zero => intro p c hp; simp [dotScan]
  | succ k ih =>
    intro p c hp
    by_cases h1 : Spec.kindAt toks p = some .Dot
    · have hl := kindAt_lt toks p _ h1
      rw [dotScan_dot _ _ _ _ h1]
      have := ih (p + 1) (c + 1) (by scalar_tac)
      scalar_tac
    by_cases h2 : Spec.kindAt toks p = some .Ellipsis
    · have hl := kindAt_lt toks p _ h2
      rw [dotScan_ellipsis _ _ _ _ h2]
      have := ih (p + 1) (c + 3) (by scalar_tac)
      scalar_tac
    · rw [dotScan_stop _ _ _ _ h1 h2]
      simp

end seedbed_python.parser
