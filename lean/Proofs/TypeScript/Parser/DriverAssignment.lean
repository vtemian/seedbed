import Proofs.TypeScript.Parser.DriverLoop
import Proofs.TypeScript.Parser.StageChoice
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

private theorem arrow_reply (src : Source) (ctx : Initial.Context) (pos d : Nat) :
    Full.afterYieldReply pos d (.fail .miss) =
      Initial.run (Full.incremental Full.driverRules) src d .arrow_function ctx pos :=
  (Full.incremental_pending (extra := Full.driverRules) (r := .arrow_function)
    (src := src) (depth := d) (ctx := ctx) (pos := pos) (entry := none) rfl rfl).symm

private theorem after_yield (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (ih : Children src q.depth.val) (first : Initial.Reply Full.Node) (r : Reply) (t : full.Parser)
    (post : dispatch.StagePost (NodeValue (specSource src)) s r t first) :
    resume t (.AfterYield q) r ⦃ next u => Delivers src (q.depth.val + 1)
      (fun result out => dispatch.StagePost (NodeValue (specSource src)) s result out
        (Full.afterYieldReply q.pos.val q.depth.val first)) next u ⦄ := by
  obtain ⟨ext, result⟩ := post
  cases r with
  | Ok p =>
    obtain ⟨v, stop, tr, rfl, rel, tokens⟩ := result
    simp only [resume, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, v, stop, { tr with marks :=
      ⟨.assignment_expression, "yield", q.pos.val, stop⟩ :: tr.marks }, rfl, rel, tokens⟩
  | Err err =>
    cases err with
    | Pending d =>
      obtain ⟨ht, rfl⟩ := result
      simp only [resume, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, ht, rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, WP.spec_ok]
      case Miss =>
        obtain ⟨ht, rfl⟩ := result
        apply Delivers.call (Nat.lt_succ_self _)
          (ih t q (.Node .ArrowFunction) ctx rfl (by rw [ext.1, hm]) hc ext.2.1)
        intro reply out arrow
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        rw [arrow_reply (specSource src) ctx]
        apply change_relation (dispatch.StagePost.retry ext ht arrow)
        intro _ _ _ _ hit _
        have impossible := (arrow_reply (specSource src) ctx q.pos.val q.depth.val).trans hit
        by_cases zero : q.depth.val = 0 <;>
          simp [Full.afterYieldReply, Initial.choiceReply, Initial.markReply, zero] at impossible
      case TooLarge =>
        apply Delivers.done
        exact ⟨ext, result⟩
      all_goals
        apply Delivers.done
        exact ⟨ext, by rw [result]; rfl⟩

theorem assignment_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1)
      (fun r out => dispatch.StagePost (NodeValue (specSource src)) s r out
        (Initial.run (Full.incremental Full.driverRules) (specSource src) (q.depth.val + 1)
          .assignment_expression ctx q.pos.val))
      (.Call (.Node .YieldExpression) q (.AfterYield q)) s := by
  rw [Initial.run, Full.runFrom_incremental_assignment (extra := Full.driverRules)
    q.depth.val rfl rfl]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .YieldExpression) ctx rfl hm hc h)
  intro r out post
  exact after_yield src s q ctx hm hc ih
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .yield_expression ctx q.pos.val) r out post

end seedbed_typescript.parser.driver
