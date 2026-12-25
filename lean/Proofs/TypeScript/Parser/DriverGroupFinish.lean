import Proofs.TypeScript.Parser.DriverGroupClose
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.atom

open Spec.TypeScript

private theorem call_expression (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank left])
    (hl : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    let child : full.Request := ⟨left.span.stop, q.depth, { q.context with allow_in := true }⟩
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.groupFinish src.spec ctx q.pos.val (specToken left)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .expression (ctx.enter .allowIn) left.span.stop.val)))
      (.Call (.Node .Expression) child (.Group ⟨s.log.live, q.context, left.span⟩)) t := by
  intro child
  have allowed : child.context = full.project (ctx.enter .allowIn) := by
    simp only [child, hc]
    rfl
  have mode : (ctx.enter .allowIn).mode = specMode t.mode :=
    (Initial.Context.enter_mode _ _).trans (hm.trans (congrArg specMode ext.1.symm))
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) (ctx := ctx.enter .allowIn) .Expression rfl mode allowed ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec left.span.stop.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .expression (ctx.enter .allowIn) left.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, finish]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, finish, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := reply
    have bounds := reader.scanned_bounds (x := left) hl
    have step := Full.Read.incremental_progress (r := .expression) rfl bounds.2 hit
    obtain ⟨p, unpacked, valid⟩ := cursor.unpack_spec rel step.1.le
    have lo := bounds.1.trans (valid.lo.trans valid.gap)
    rw [hit, valid.end_eq, hc]
    simp only [resume, finish, unpacked, Std.bind_ok]
    exact close_spec src s u ctx q.pos.val (q.depth.val + 1) left p v tr
      (hm.trans (congrArg specMode grow.1.symm)) h32 grow lo valid.node_rel.2.2
      (by simp [tokens, ht])

theorem group_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val)
    (hl : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    group s q left ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.groupFinish src.spec ctx q.pos.val (specToken left)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .expression (ctx.enter .allowIn) left.span.stop.val))) next t ⦄ := by
  simp only [group, trace.Trace.checkpoint, Std.bind_ok]
  step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  simp only [WP.spec_ok]
  exact call_expression src s { s with log } q ctx left hm hc h h32 ih
    (full.Extends.append_log hv ht) ht hl

end seedbed_typescript.parser.driver.atom
