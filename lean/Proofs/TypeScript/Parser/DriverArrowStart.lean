import Proofs.TypeScript.Parser.DriverArrowBody
import Proofs.TypeScript.Parser.DriverArrowDelimited
import Proofs.TypeScript.Parser.DriverArrowRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next u => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec (q.depth.val + 1)
        .arrow_function ctx q.pos.val)) next u ⦄ := by
  rw [Full.run_incremental_arrow_choices _ rfl]
  unfold start
  apply WP.spec_bind (arrow_read.read_spec src s.mode q ctx false hm hc)
  intro first read
  cases first with
  | Ok lead => exact body_spec src s q ctx lead false _ _ hm hc h h32 ih read
  | Err err =>
    cases err <;> try exact False.elim read
    case Exhausted =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, by rw [Full.arrowResult, read]; rfl⟩
    rw [Full.arrowResult, read]
    dsimp only [Initial.choiceReply]
    apply WP.spec_bind (arrow_read.read_spec src s.mode q ctx true hm hc)
    intro second again
    cases second with
    | Ok lead => exact body_spec src s q ctx lead true _ _ hm hc h h32 ih again
    | Err e =>
      cases e <;> try exact False.elim again
      case Exhausted =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, by rw [Full.arrowResult, again]; rfl⟩
      rw [Full.arrowResult, again]
      exact delimited_spec src s q ctx hm hc h h32 ih

end seedbed_typescript.parser.driver.arrow
