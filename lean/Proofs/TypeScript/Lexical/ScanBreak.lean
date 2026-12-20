import Proofs.TypeScript.Lexical.LeadingBreak
import Proofs.TypeScript.Lexical.LineBreak
import Proofs.TypeScript.Lexical.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

theorem scan_line_break_iff (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan src pos goal mode ⦃ r => ∀ t, r = .Ok t →
      t.preceding_line_break ⦃ flag => flag = true ↔ ∃ i n, pos.val ≤ i ∧ n ≤ t.span.start.val ∧
        lineTerminatorSequence (specSource src) i = some n ⦄ ⦄ := by
  apply WP.spec_mono (scan_correct src pos goal mode)
  rintro _ hr t rfl
  have ht : Initial.scan (specSource src) pos.val (specGoal goal) (specMode mode) =
      .ok (specToken t) := hr.symm
  apply WP.spec_mono (token.Token.preceding_line_break_spec t)
  rintro _ rfl
  exact (Initial.scan_break ht).iff

end seedbed_typescript.scanner
