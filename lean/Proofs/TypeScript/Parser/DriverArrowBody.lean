import Proofs.TypeScript.Parser.DriverArrowCommit
import Proofs.TypeScript.Parser.DriverMissing
import Spec.TypeScript.Full.ArrowResult
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

private theorem call_body (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (isAsync : Bool) (label : String) (head : Head)
    (a : Full.ArrowHead) (stop : Nat) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (rel : HeadRel (specSource src) s t ctx head a stop first.tokens) :
    let inner := ctx.enter (.conciseArrow isAsync)
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.arrowFinish ctx q.pos.val label a first (Full.recoverExpression (specSource src) inner stop
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .concise_body inner stop))))
      (.Call (.Node .ConciseBody) ⟨head.body_start, q.depth, full.project inner⟩
        (.ArrowBody head)) t := by
  intro inner
  let child : full.Request := ⟨head.body_start, q.depth, full.project inner⟩
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .ConciseBody) inner rfl hm rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .concise_body inner head.body_start.val) at post
  rw [rel.stop] at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, finish, rel.saved]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, finish, WP.spec_ok]
      case Miss =>
        rw [reply.2, Full.recoverExpression_miss, Full.arrowFinish_missing, ← rel.stop]
        apply WP.spec_bind (missing_expression_spec src s u inner head.body_start
          (by rw [more.1]; exact hm) grow (depth := q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨b, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .concise_body) rfl rel.bounds.2 hit
    have valid : full.NodeRel (specSource src) u p b p.span.stop.val := ⟨rfl, span, means⟩
    have hd := rel.decode more.2.2.1 valid (rel.bounds.1.trans progress.1.le)
    rw [hit]
    simp only [resume, finish, Full.recoverExpression, Initial.choiceReply, Full.arrowFinish]
    apply WP.spec_mono (publish_spec grow.2.1 h32 hd (by rw [Full.ArrowHead.build, span, ← rel.start]; rfl))
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node, rfl, built⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node, rfl, built⟩, ?_⟩
    simp [same, tokens, rel.tokens]

theorem body_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (lead : arrow_read.Lead) (isAsync : Bool) (label : String) (rest : Initial.Reply Full.Node)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (read : arrow_read.ReadPost (specSource src) ctx q.pos (.Ok lead)
      (Initial.attemptReply (Full.simpleArrowRead (specSource src) ctx q.pos.val q.depth.val isAsync))) :
    body s q lead isAsync ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.choiceReply (Full.arrowResult (specSource src) ctx q.pos.val q.depth.val isAsync
        label (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val))
        rest)) next u ⦄ := by
  obtain ⟨tr, hit, tokens, scanned⟩ := read
  rw [Full.arrowResult_choice hit]
  unfold body
  step with commit_spec (specSource src) s q ctx lead hc h h32 scanned as ⟨r, t, ext, result⟩
  rcases result with ⟨rfl, size⟩ | ⟨head, rfl, rel⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, size⟩
  rw [WP.spec_ok]
  simp only [hc]
  exact call_body src s t q ctx isAsync label head (lead.head ctx q.pos)
    lead.marker.span.stop.val tr (by rw [ext.1, hm]) h h32 ih ext (by rw [tokens]; exact rel)

end seedbed_typescript.parser.driver.arrow
