import Proofs.TypeScript.Parser.DriverTypeGroupClose
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_group

open Spec.TypeScript

private theorem call_type (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank left])
    (hl : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.typeGroupFinish src.spec ctx q.pos.val (specToken left)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .type ctx left.span.stop.val)))
      (.Call (.Node .«Type») { q with pos := left.span.stop }
        (.Types (.Group ⟨s.log.live, q.context, left.span⟩))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t { q with pos := left.span.stop } (.Node .«Type») ctx rfl
      (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec left.span.stop.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .type ctx left.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, resume_type, finish]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_type, finish, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := reply
    have bounds := reader.scanned_bounds (x := left) hl
    have step := Full.Read.incremental_progress (r := .type) rfl bounds.2 hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel step.1.le
    rw [hit, valid.end_eq, hc]
    simp only [resume, resume_type, finish, unpack, Std.bind_ok]
    exact close_spec src s u ctx q.pos.val (q.depth.val + 1) left item v tr
      (hm.trans (congrArg specMode grow.1.symm)) h32 grow
      (bounds.1.trans (valid.lo.trans valid.gap)) valid.bound valid.node_rel.2.2
      (by simp [tokens, ht])

private theorem group_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val)
    (hl : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    group s q left ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.typeGroupFinish src.spec ctx q.pos.val (specToken left)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
          .type ctx left.span.stop.val))) next t ⦄ := by
  simp only [group, trace.Trace.checkpoint, Std.bind_ok]
  step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  simp only [WP.spec_ok]
  exact call_type src s { s with log } q ctx left hm hc h h32 ih
    (full.Extends.append_log hv ht) ht hl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .parenthesized_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_parenthesized_type _ rfl, Full.typeGroupReply]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok left =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases hl : specTokenKind left.kind = .leftParen
    · simp only [ite_eq_left hl, show (specToken left).span.stop = left.span.stop.val by rfl]
      exact group_spec src s q ctx left hm hc h h32 ih hs.symm
    · simp only [ite_eq_right hl, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩

end seedbed_typescript.parser.driver.type_group
