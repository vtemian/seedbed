import Proofs.TypeScript.Parser.DriverSwitch
import Proofs.TypeScript.Parser.DriverTry
import Proofs.TypeScript.Parser.DriverCatchBinding
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.control

open Spec.TypeScript

theorem case_clause_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q .Case ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .case_clause ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_case_clause _ rfl]
  apply start_spec src s q ctx .Case hm hc h h32 ih .case_clause
    "case" (fun call a => Full.clauseTest src.spec ctx call a)
  intro t lead tr ready
  simp only [«begin», ask_eq, Std.bind_ok, WP.spec_ok]
  exact switch.case_spec ready

theorem default_clause_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q .Default ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .default_clause ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_default_clause _ rfl]
  apply start_spec src s q ctx .Default hm hc h h32 ih .default_clause
    "default" (fun call a => Full.clauseColon src.spec ctx call a none)
  intro t lead tr ready
  rw [«begin»]
  exact switch.colon_spec ready (test := none) (id := none) rfl

theorem switch_statement_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q .Switch ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .switch_statement ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_switch_statement _ rfl]
  apply start_spec src s q ctx .Switch hm hc h h32 ih .switch_statement
    "switch" (Full.switchOpen src.spec ctx)
  intro t lead tr ready
  rw [«begin»]
  exact switch.opening_spec ready

theorem catch_clause_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q .Catch ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .catch_clause ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_catch_clause _ rfl]
  apply start_spec src s q ctx .Catch hm hc h h32 ih .catch_clause
    (Full.catchLabel src.spec ctx q.pos.val) (Full.catchAfter src.spec ctx)
  intro t lead tr ready
  rw [«begin»]
  exact handlers.binding_spec ready

theorem finally_clause_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q .Finally ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .finally_clause ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_finally_clause _ rfl]
  apply start_spec src s q ctx .Finally hm hc h h32 ih .finally_clause
    "finally" (fun call _ => Full.controlBlock src.spec ctx call)
  intro t lead tr ready
  rw [«begin»]
  apply WP.spec_bind (handlers.last_spec ready)
  intro k go
  rw [WP.spec_ok]
  exact go

theorem try_statement_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q .Try ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .try_statement ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_try_statement _ rfl]
  apply start_spec src s q ctx .Try hm hc h h32 ih .try_statement
    "try" (Full.tryBody src.spec ctx)
  intro t lead tr ready
  rw [«begin»]
  apply WP.spec_bind (handlers.try_spec ready)
  intro k go
  rw [WP.spec_ok]
  exact go

end seedbed_typescript.parser.driver.control
