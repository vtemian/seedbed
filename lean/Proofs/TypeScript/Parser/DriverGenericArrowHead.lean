import Proofs.TypeScript.Parser.DriverArrowProbe
import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.GenericArrowHeadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.generic_arrow_head

open Spec.TypeScript

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val)
    (on : Full.driverRules .generic_arrow_head = true) :
    start src s.mode q ⦃ next => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .generic_arrow_head ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_generic_arrow_head _ on, Full.genericArrowHeadReply]
  unfold start
  apply WP.spec_bind (arrow_probe.decide_spec src s.mode q ctx false true hm hc)
  intro result post
  cases result with
  | Err err =>
    cases err <;> simp only [arrow_probe.DecisionPost] at post
    case Lexical =>
      rw [post]
      simp only [failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    rw [post]
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | Ok decision =>
    simp only [arrow_probe.DecisionPost] at post
    rw [post]
    cases decision with
    | Declined =>
      simp only [failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | Possible | Definite =>
      simp only [arrow_probe.Decision.decode, WP.spec_ok]
      exact Delivers.forward (ih s q (.Delimited .TypeParameters) ctx rfl hm hc h)

end seedbed_typescript.parser.driver.generic_arrow_head
