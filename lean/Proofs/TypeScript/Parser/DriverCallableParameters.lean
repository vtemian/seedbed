import Proofs.TypeScript.Parser.DriverCallableHead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

private theorem parameters_eq (head : Head) (ctx : Initial.Context) (pos : Usize)
    (hc : head.lead.q.context = full.project ctx) :
    parameters head pos = ok (.Call (.Delimited .ParameterList)
      ⟨pos, head.lead.q.depth, full.project (ctx.enter (.parameters .ordinary))⟩
      (.Callable (.Parameters head))) := by
  simp only [parameters, hc]
  rfl

theorem after_parameters_spec (src : Slice U8) (s t u : full.Parser) (head : Head)
    (ctx : Initial.Context) (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (pos : Usize) (first : Initial.Derivation) (r : Reply)
    (hm : ctx.mode = specMode t.mode) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src head.lead.q.depth.val) (saved : head.lead.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t ctx origin types pos.val)
    (hi : pos.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (post : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val
        .parameter_list (ctx.enter (.parameters .ordinary)) pos.val)) :
    let call := Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val
    after_parameters src u head r ⦃ next out => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src head.lead.q.pos.val s (Full.callableAfterParameters (specSource src) ctx head.lead.q.pos.val pos.val
        call origin types first (call .parameter_list (ctx.enter (.parameters .ordinary)) pos.val)))
      next out ⦄ := by
  intro call
  change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
    (call .parameter_list (ctx.enter (.parameters .ordinary)) pos.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_parameters, saved]
      exact cursor_pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_parameters, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss =>
        simp only [full.FailurePost, reply.2, Full.callableAfterParameters, Initial.cutReply,
          valid.anchor]
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨ps, _, last, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.incremental_progress (r := .parameter_list) rfl hi hit
    have kept : head.Valid (specSource src) u ctx origin types pos.val := valid.grow more.2.2.1
    obtain ⟨fields, lo⟩ := kept.parameters rel progress.1.le
    have ready : Returning src s u ⟨head.aligned span, items⟩ ctx origin types ps pos.val
        (first.append last) span.stop :=
      ⟨hm.trans (congrArg specMode more.1.symm), h, h32, ih, saved, grow, fields, valid.anchor,
        lo, rel.bound, valid.lower.trans (progress.1.le.trans rel.cursor.le),
        by simp [tokens, ht, Initial.Derivation.append]⟩
    rw [hit, rel.cursor, after_parameters_ok]
    exact result_spec ready

theorem parameters_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (pos : Usize) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.lead.q.depth.val)
    (saved : head.lead.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ctx origin types pos.val)
    (hi : pos.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    let call := Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val
    parameters head pos ⦃ next => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src head.lead.q.pos.val s (Full.callableAfterParameters (specSource src) ctx head.lead.q.pos.val pos.val
        call origin types first (call .parameter_list (ctx.enter (.parameters .ordinary)) pos.val)))
      next t ⦄ := by
  intro call
  rw [parameters_eq head ctx pos valid.context, WP.spec_ok]
  let scope := ctx.enter (.parameters .ordinary)
  let q : full.Request := ⟨pos, head.lead.q.depth, full.project scope⟩
  have mode : scope.mode = specMode t.mode := (Initial.Context.enter_mode _ _).trans hm
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Delimited .ParameterList) scope rfl mode rfl ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
    (call .parameter_list scope pos.val) at post
  simp only [driver.resume, resume]
  exact after_parameters_spec src s t u head ctx origin types pos first r
    hm h h32 ih saved ext valid hi ht post

theorem parenthesized_spec (src : Slice U8) (s t : full.Parser) (lead : Lead)
    (ctx : Initial.Context) (hm : ctx.mode = specMode t.mode) (hc : lead.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src lead.q.depth.val)
    (saved : lead.saved = s.log.live) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens)
    (seen : ∃ left, Initial.scan (specSource src) lead.q.pos.val .normal ctx.mode = .ok left ∧
      left.kind = .leftParen) :
    parameters ⟨lead, .Function, lead.q.pos, lead.q.pos, none⟩ lead.q.pos ⦃ next =>
      Delivers src (lead.q.depth.val + 1) (cursorPost src lead.q.pos.val s (Full.callableRun (specSource src) ctx
        lead.q.pos.val lead.q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val)
        .function none {})) next t ⦄ := by
  obtain ⟨left, hs, hk⟩ := seen
  have bounds := (Initial.scan_valid hs).1.1.bounds
  have hi := bounds.1.trans bounds.2
  let head : Head := ⟨lead, .Function, lead.q.pos, lead.q.pos, none⟩
  have valid : head.Valid (specSource src) t ctx .function none lead.q.pos.val :=
    ⟨hc, True.intro, rfl, rfl, by simp [Full.CallableOrigin.afterPrefix], Nat.le_refl _,
      by simp [Full.CallableOrigin.afterPrefix]⟩
  simp only [Full.callableRun, Full.callableParametersReply, hs, ite_eq_left hk]
  exact parameters_spec src s t head ctx .function none lead.q.pos {} hm h h32 ih saved ext
    valid hi (by simp [ht])

end seedbed_typescript.parser.driver.callable
