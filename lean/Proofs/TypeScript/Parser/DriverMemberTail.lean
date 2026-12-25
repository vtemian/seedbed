import Proofs.TypeScript.Parser.DriverMemberProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t : full.Parser}

theorem Ready.call_spec (h : p.Ready t) (recur : p.Recur) :
    p.sends (Initial.choiceReply
      (Full.accessChild p.site "call" p.cursor (fun (args : Full.Delimited) => .call args.items)
        (p.read .arguments p.ctx p.cursor))
      (Full.accessMember p.source p.ctx p.site p.read p.cursor))
      (.Call (.Delimited .Arguments) p.child (.Members (.Call p.input))) t := by
  apply Delivers.call (Nat.lt_succ_self _) (h.runChild (.Delimited .Arguments) p.context)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue p.source) t r u
    (p.read .arguments p.ctx p.cursor) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  rw [resume, resume_member]
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_call, p.saved]
      apply pending_spec p.valid grow
      rw [reply.2]
      rfl
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        simp only [after_call, Full.accessChild, Initial.choiceReply]
        exact (h.move more reply.1).common_spec recur
      all_goals
        simp only [after_call, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .arguments) rfl h.bounds.2 hit
    rw [rel.cursor] at progress
    rw [hit, rel.cursor]
    simp only [after_call, Full.accessChild, Initial.choiceReply]
    exact h.append_spec recur _ (.call value.items) _ "call" tr more progress tokens
      (by rw [← rel.cursor]; exact Full.Read.run_logical (src := p.source) h.bounds.2 hit)
      (h.call_projects more progress rel.inner.2)

theorem Ready.tail_step (h : p.Ready t) (recur : p.Recur) :
    tail p.src t p.input ⦃ next u =>
      p.sends (Full.accessStep p.source p.ctx p.site p.read p.cursor) next u ⦄ := by
  cases owner : p.head.owner with
  | Member =>
    have step := h.common_spec recur
    simp only [tail, input, site, owner, Owner.site, Full.accessStep] at step ⊢
    exact step
  | Left =>
    have step := h.call_spec recur
    simp only [tail, input, site, owner, Owner.site, Full.accessStep,
      request, Std.bind_ok, WP.spec_ok] at step ⊢
    exact step

end seedbed_typescript.parser.driver.member.Path

namespace seedbed_typescript.parser.driver.member

open Spec.TypeScript

private theorem run_tail (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.inner.depth.val)
    (hm : ctx.mode = specMode s.mode) (hc : head.inner.context = full.project ctx)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (rel : full.NodeRel src.spec t left a left.span.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (fuel : Nat) (enough : src.spec.bytes.length - left.span.stop.val < fuel) :
    tail src t ⟨head, left⟩ ⦃ next u => Delivers src (head.inner.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.accessRest src.spec ctx head.owner.site
        (Full.Read.run (Full.incremental Full.driverRules) src.spec head.inner.depth.val)
        a left.span.stop.val fuel))) next u ⦄ := by
  induction fuel generalizing t left a first with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel recur =>
    let p : Path := ⟨src, s, head, ctx, left, a, first, fuel, h, h32, ih, hm, hc, saved, enough⟩
    have ready : p.Ready t := ⟨ext, rel, ht⟩
    have next : p.Recur := by
      intro out item v tr grow node tokens bound
      exact recur out item v tr grow node tokens bound
    rw [Full.accessRest_succ]
    exact ready.tail_step next

theorem tail_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.inner.depth.val)
    (hm : ctx.mode = specMode s.mode) (hc : head.inner.context = full.project ctx)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (rel : full.NodeRel src.spec t left a left.span.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed) :
    tail src t ⟨head, left⟩ ⦃ next u => Delivers src (head.inner.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.accessRest src.spec ctx head.owner.site
        (Full.Read.run (Full.incremental Full.driverRules) src.spec head.inner.depth.val)
        a left.span.stop.val (src.spec.bytes.length - left.span.stop.val + 1)))) next u ⦄ := by
  exact run_tail src s t head ctx left a first h h32 ih hm hc saved ext rel ht _ (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.member
