import Proofs.TypeScript.Parser.DriverDelimitedIssue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

private theorem ordered {first : Result dispatch.StageError}
    {k : dispatch.StageError → Result dispatch.StageError} {x y : Initial.Failure}
    (initial : first ⦃ e => StageFailure e x ⦄)
    (rest : k (.Parse .Miss) ⦃ e => StageFailure e y ⦄)
    (keep : ∀ e, e ≠ .Parse .Miss → k e = ok e) :
    (do let e ← first; k e) ⦃ r => StageFailure r (Full.issueChoice x y) ⦄ := by
  apply WP.spec_bind initial
  intro e agree
  by_cases miss : e = .Parse .Miss
  · rw [Full.issueChoice, ite_eq_left (agree.miss_iff.mp miss), miss]
    exact rest
  · rw [Full.issueChoice, ite_eq_right (mt agree.miss_iff.mpr miss), keep e miss, WP.spec_ok]
    exact agree

theorem delimited_spec (src : Slice U8) (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    delimited src mode q ⦃ e => StageFailure e
      (Full.delimitedResult (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  have one (isAsync generic : Bool) :=
    delimited_arrow.issue_spec src mode q ctx isAsync generic hm hc
  unfold delimited Full.delimitedResult
  apply ordered (one false false)
  simp only [Std.bind_ok]
  apply ordered (one false true)
  simp only [Std.bind_ok]
  apply ordered (one true false)
  simp only [Std.bind_ok]
  exact one true true
  all_goals
    intro e ne
    cases e with
    | Pending => simp only [Std.bind_ok]; rfl
    | Parse reason =>
      cases reason
      case Miss => exact False.elim (ne rfl)
      all_goals simp only [Std.bind_ok]; rfl

end seedbed_typescript.parser.driver.arrow
