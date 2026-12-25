import Proofs.TypeScript.Parser.DriverJSDocNext
import Proofs.TypeScript.Parser.DriverCut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript

private theorem loop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (depth : Nat) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid)
    (ih : Children src depth) (fuel : Nat) : Loop src s ctx depth fuel := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ bound
    exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    intro t head items first hc hd saved ext valid ht ready bound
    have progress : Full.ArrayProgress src.spec (readItem src ctx depth) := by
      intro p v q tr hi hit
      exact Full.Read.incremental_progress (r := .jsdoc_parameter) rfl hi hit
    have stop : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : items.span.stop ≤ src.spec.bytes.length := stop.le.trans valid.rel.bounds.2
    have context : (child head).context = full.project (ctx.enter .type) := by
      unfold child
      rw [hc]
      rfl
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have room : (child head).depth.val < depth + 1 := Nat.lt_succ_of_le hd.le
    rw [listPost, Full.jsdocCollect_step progress]
    apply Delivers.call room
      (ih t (child head) (.Node .JsdocParameter) (ctx.enter .type) hd mode context ext.2.1)
    intro r u post
    change dispatch.StagePost (dispatch.DocParameterValue src.spec head.items.span.stop.val) t r u
      (readItem src ctx head.depth.val head.items.span.stop.val) at post
    rw [hd, ← stop] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    have mode' := mode.trans (congrArg specMode more.1.symm)
    rw [resume, resume_type]
    cases r with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [after_item, saved, pending]
        apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
        rintro log ⟨ok, _, tokens⟩
        rw [WP.spec_ok]
        apply Delivers.done
        exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss =>
          rw [reply.2]
          simp only [after_item]
          exact close_spec src s u head head.items.span.stop ctx items first depth mode' hc grow
            (valid.grow more) (Closing.miss (src := src.spec) (valid.grow more) ready)
            (by rw [reply.1]; exact ht)
        all_goals
          simp only [after_item, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨value, next, tr, hit, arg, tokens⟩ := reply
      have advance := (progress hi hit).1
      rw [stop] at arg advance
      rw [hit]
      simp only [Full.prependReply_append]
      exact consumed src s u head ctx items (first.append tr) depth fuel mode' hc hd saved grow
        (valid.grow more) (by simp [tokens, ht]) bound recur arg advance

theorem parameters_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    parameters src s q ⦃ next t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue src.spec) s
        (Full.Read.run (Full.incremental Full.driverRules) src.spec
          (q.depth.val + 1) .jsdoc_parameters ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_jsdoc_parameters _ rfl, Full.jsdocListReply]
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
    have bounds := reader.scanned_bounds (x := left) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases hk : specTokenKind left.kind = .leftParen
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint,
      list.begin_eq, Std.bind_ok]
    step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    simp only [request_eq, Std.bind_ok, WP.spec_ok]
    refine Delivers.tagged _ _ _ ?_
    let head : list.Head := ⟨s.log.live, left.span.start, q.depth, q.context,
      ⟨⟨left.span.stop, left.span.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
    have opening := list.Head.Valid.initial src.spec { s with log } s.log.live left.span.start
      q.depth q.context left.span.stop bounds.1 bounds.2
    exact loop_spec src s ctx q.depth.val hm h ih (src.spec.bytes.length - left.span.stop.val + 1)
      { s with log } head (Full.emptyArrayItems left.span.stop.val) {tokens := [specToken left]}
      hc rfl rfl
      (full.Extends.append_log hv ht) opening (by simp [ht]) (.inl rfl) (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.jsdoc_parameters
