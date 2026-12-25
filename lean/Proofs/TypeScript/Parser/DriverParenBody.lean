import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverParenReject
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.ParenArrowRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.paren_arrow

open Spec.TypeScript

theorem colon_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) :
    colon src mode pos = ok (Full.parenColon src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [colon, eq, Std.bind_ok, Full.parenColon, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    change token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq x.kind .Colon =
      ok (specTokenKind x.kind == .colon)
    rw [kind_eq]
    apply congrArg (fun b : Bool => ok b)
    apply Bool.eq_iff_iff.mpr
    simp [show specTokenKind .Colon = .colon by rfl]

private theorem needs_colon_eq {src : Source} {t : full.Parser} {ctx : Initial.Context}
    {a : Full.ArrowHead} (input : Body) (hc : input.head.lead.q.context = full.project ctx)
    (fields : arrow.ParenFields src t ctx input.head.start input.head.lead.q.pos
      input.head.modifier input.head.type_parameters input.parameters input.result input.marker a) :
    needs_colon input = ok (Full.parenNeedsColon ctx input.head.lead.definite a) := by
  have present : input.result.isSome = a.result.isSome := by
    have ty := fields.annotation
    cases hr : input.result with
    | none =>
      rw [hr, full.resolveOptional] at ty
      rw [← Option.some.inj ty]
      rfl
    | some id =>
      rw [hr, full.resolveOptional] at ty
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp ty
      rw [← eq]
      rfl
  rw [needs_colon, hc, Full.parenNeedsColon, ← present]
  simp only [show (full.project ctx).allow_arrow_return = ctx.flags.allowArrowReturn by rfl]
  cases input.head.lead.definite <;> cases ctx.flags.allowArrowReturn <;>
    cases input.result <;> rfl

private theorem finish_eq (src : reader.Input) [src.Fresh] (t : full.Parser) (input : Body) (ctx : Initial.Context)
    (a : Full.ArrowHead) (x : dispatch.Value) (p : cursor.Read)
    (unpacked : cursor.unpack x = ok (some p)) (hm : ctx.mode = specMode t.mode)
    (hc : input.head.lead.q.context = full.project ctx)
    (fields : arrow.ParenFields src.spec t ctx input.head.start input.head.lead.q.pos
      input.head.modifier input.head.type_parameters input.parameters input.result input.marker a) :
    finish src t input (.Ok x) =
      if Full.parenNeedsColon ctx input.head.lead.definite a &&
          !Full.parenColon src.spec ctx p.stop.val then
        rollback t input.head.lead.saved
      else cursor.publish t ⟨⟨input.head.start, p.node.span.stop⟩, full.project ctx,
        .ParenArrow input.head.lead.q.pos input.head.modifier input.head.type_parameters
          input.parameters input.result input.marker p.node.id⟩ p.stop := by
  simp only [finish, unpacked, needs_colon_eq input hc fields, colon_eq src t.mode p.stop ctx hm,
    Std.bind_ok, hc]
  cases Full.parenNeedsColon ctx input.head.lead.definite a <;>
    cases Full.parenColon src.spec ctx p.stop.val <;> rfl

private theorem body_eq (input : Body) (ctx : Initial.Context)
    (hc : input.head.lead.q.context = full.project ctx) :
    body input = ok (.Call (.Node .ConciseBody)
      ⟨input.stop, input.head.lead.q.depth,
        full.project (Full.parenBodyScope ctx input.head.lead.is_async input.head.lead.definite)⟩
      (.ParenArrow (.Body input))) := by
  have shape (arrow : Bool) := congrArg (fun c : full.Context =>
    (ok (.Call (.Node .ConciseBody) ⟨input.stop, input.head.lead.q.depth,
      { c with
        yield_context := false
        await_context := input.head.lead.is_async
        allow_arrow_return := arrow }⟩ (.ParenArrow (.Body input))) : Result Step)) hc
  simp only [body, hc]
  cases input.head.lead.definite <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  · exact shape _
  · exact shape _

theorem body_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (input : Body) (ctx : Initial.Context)
    (a : Full.ArrowHead) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (hc : input.head.lead.q.context = full.project ctx) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ih : Children src input.head.lead.q.depth.val)
    (saved : input.head.lead.saved = s.log.live) (ext : full.Extends s t)
    (fields : arrow.ParenFields src.spec t ctx input.head.start input.head.lead.q.pos
      input.head.modifier input.head.type_parameters input.parameters input.result input.marker a)
    (bounds : a.start ≤ input.stop.val ∧ input.stop.val ≤ src.spec.bytes.length)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed) :
    body input ⦃ next => Delivers src (input.head.lead.q.depth.val + 1) (cursorPost src a.start s
      (Full.parenAfterHead src.spec ctx input.head.lead.q.pos.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec input.head.lead.q.depth.val)
        input.head.lead.is_async input.head.lead.definite (.hit a input.stop.val first))) next t ⦄ := by
  simp only [body_eq input ctx hc, WP.spec_ok, Full.parenAfterHead_hit]
  let inner := Full.parenBodyScope ctx input.head.lead.is_async input.head.lead.definite
  have mode : inner.mode = specMode t.mode := by
    unfold inner Full.parenBodyScope
    cases input.head.lead.definite <;> exact hm
  let child : full.Request := ⟨input.stop, input.head.lead.q.depth, full.project inner⟩
  apply Delivers.call (Nat.lt_succ_self _)
    (ih.cursorNode (q := child) (ctx := inner) .ConciseBody rfl mode rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec input.stop.val) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec input.head.lead.q.depth.val
      .concise_body inner input.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [driver.resume, resume, finish, saved]
      exact cursor_pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [driver.resume, resume, finish, WP.spec_ok]
      case Miss =>
        rw [reply.2, Full.recoverExpression_miss, Full.parenArrowFinish_missing]
        apply WP.spec_bind (missing_expression_spec src s u inner input.stop
          (by rw [more.1]; exact mode) grow (depth := input.head.lead.q.depth.val + 1))
        intro next done
        rw [WP.spec_ok]
        exact done.cursor _
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨b, _, tr, hit, rel, ht⟩ := reply
    have progress := Full.Read.incremental_progress (r := .concise_body) rfl bounds.2 hit
    obtain ⟨p, unpacked, valid⟩ := cursor.unpack_spec rel progress.1.le
    have ready := fields.grow more.2.2.1
    have mode' := hm.trans (congrArg specMode more.1.symm)
    rw [hit, valid.end_eq]
    simp only [driver.resume, resume, finish_eq src u input ctx a value p unpacked mode' hc ready,
      Full.recoverExpression, Initial.choiceReply, Full.parenArrowFinish]
    by_cases miss : (Full.parenNeedsColon ctx input.head.lead.definite a &&
        !Full.parenColon src.spec ctx p.stop.val) = true
    · simp only [ite_eq_left miss, saved]
      exact rollback_spec h grow
    simp only [ite_eq_right miss, Full.arrowFinish]
    apply WP.spec_mono (arrow.publish_paren_spec grow.2.1 h32 ready valid.node_rel
      (bounds.1.trans valid.lo) valid.gap valid.bound)
    rintro ⟨next, out⟩ ⟨bigger, same, (⟨rfl, size⟩ | ⟨node, rfl, built⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, built, ?_⟩
    simp [same, ht, tokens]

end seedbed_typescript.parser.driver.paren_arrow
