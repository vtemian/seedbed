import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.ParenthesizedHeadRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript

theorem parenthesized_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    parenthesized q ⦃ next => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .parenthesized_head ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_parenthesized_head _ rfl, parenthesized, WP.spec_ok]
  exact Delivers.forward (ih s q (.Delimited .ParameterList) ctx rfl hm hc h)

end seedbed_typescript.parser.driver.comma
