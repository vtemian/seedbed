import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.JSDocListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc

open Spec.TypeScript

private def opening (s : full.Parser) (q : full.Request) (left : token.Token) : list.Head :=
  ⟨s.log.live, left.span.start, q.depth, q.context,
    ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩

private def after (src : reader.Input) (q : full.Request) (ctx : Initial.Context)
    (left : token.Token) (why : Initial.Failure) :=
  Initial.markReply .jsdoc_parameters "list" q.pos.val
    (Initial.prependReply {tokens := [specToken left]}
      (Full.jsdocListAfter src.spec ctx (specToken left) why))

private theorem close_spec (src : reader.Input) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode t.mode)
    (hc : q.context = full.project ctx) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens ++ [left])
    (hl : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    close src t (opening s q left) ⦃ next u => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (after src q ctx left .miss)) next u ⦄ := by
  have bounds := reader.scanned_bounds (x := left) hl
  simp only [close, opening, hc, after, Full.jsdocListAfter, Full.jsdocListClose,
    show (full.project ctx).type_probe = ctx.flags.typeProbe by rfl,
    show (specToken left).span.stop = left.span.stop.val by rfl]
  apply WP.spec_bind (type_close.read_spec src t left.span.stop .RightParen ctx hm ext.2.1 bounds.2)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightParen = .rightParen by rfl] at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨right, p, last, hit, ⟨endEq, rfl, le, bound⟩, seen⟩ := post
    rw [hit]
    simp only [endEq]
    erw [WP.spec_ok]
    have ready := list.Head.Valid.initial src.spec u s.log.live left.span.start q.depth
      q.context left.span.stop bounds.1 bounds.2
    apply Delivers.done
    refine ⟨grow, _, _, _, rfl, ⟨_, _, rfl, rfl, rfl, bounds.1, le, bound, ready.rel⟩, ?_⟩
    simp [seen, ht, Initial.Derivation.append]

private theorem call_item (src : reader.Input) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens ++ [left])
    (hl : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken left)) :
    Delivers src (q.depth.val + 1) (relatedPost (dispatch.DelimitedValue src.spec) s
      (after src q ctx left (Full.jsdocListIssue src.spec ctx q.depth.val left.span.stop.val)))
      (.Call (.Node .JsdocParameter) ⟨left.span.stop, q.depth,
        { q.context with yield_context := false, await_context := false }⟩
        (.Types (.DocList (opening s q left)))) t := by
  let child : full.Request := ⟨left.span.stop, q.depth,
    { q.context with yield_context := false, await_context := false }⟩
  have hctx : child.context = full.project (ctx.enter .type) := by
    unfold child
    rw [hc]
    rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .JsdocParameter) (ctx.enter .type) rfl
      (hm.trans (congrArg specMode ext.1.symm)) hctx ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .jsdoc_parameter (ctx.enter .type) left.span.stop.val) at post
  rw [Full.incremental_jsdoc_parameter_unavailable rfl rfl] at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Ok =>
    obtain ⟨_, _, _, hit, _⟩ := reply
    contradiction
  | Err err =>
    cases err with
    | Pending target =>
      rw [Initial.Reply.fail.inj reply.2]
      simp only [resume, resume_type, after_item, opening, pending]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, rfl⟩
    | Parse e =>
      cases e <;> simp only [resume, resume_type, after_item]
      case Miss =>
        rw [Initial.Reply.fail.inj reply.2]
        exact close_spec src s u q ctx left (hm.trans (congrArg specMode grow.1.symm)) hc
          grow (reply.1.trans ht) hl
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [Initial.Reply.fail.inj reply]; rfl

theorem parameters_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    parameters src s q ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .jsdoc_parameters ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_jsdoc_parameters _ rfl rfl rfl, Full.jsdocListReply]
  unfold parameters
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok left =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases hk : specTokenKind left.kind = .leftParen
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint,
      list.begin_eq, Std.bind_ok]
    step with trace.Trace.trace_push_spec s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [WP.spec_ok]
    exact call_item src s { s with log } q ctx left hm hc h ih
      (full.Extends.append_log hv ht) ht hs.symm

end seedbed_typescript.parser.driver.jsdoc
