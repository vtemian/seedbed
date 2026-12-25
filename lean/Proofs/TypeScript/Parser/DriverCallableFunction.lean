import Proofs.TypeScript.Parser.DriverCallableTypes
import Proofs.TypeScript.Parser.DriverCallableLook
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    function s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .function_type ctx q.pos.val)) next s ⦄ := by
  apply function_spec src s q ctx hm hc h h32 ih
  intro t ext ht
  exact look_spec src s t ⟨q, s.log.live⟩ ctx (hm.trans (congrArg specMode ext.1.symm))
    hc h h32 ih rfl ext ht

end seedbed_typescript.parser.driver.callable
