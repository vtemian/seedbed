import Proofs.TypeScript.Parser.DriverEnumClose
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverListComma
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.enumeration

open Spec.TypeScript
open list (Head)

theorem tail_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (ident : full.NodeId) (id : Full.Node) (key : full.Means (specSource src) t ident id)
    (depth fuel : Nat) (h32 : U32.max < Usize.max) (h : s.log.Valid) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - items.span.stop < fuel) :
    next ident head ⦃ k => Delivers src (depth + 1)
      (nodePost src s (Initial.prependReply first
        (Full.commaCollect (specSource src) ctx items (Initial.run (Full.incremental Full.driverRules)
          (specSource src) depth .enum_member (ctx.enter .type))
          (Full.enumFinish (specSource src) ctx head.start.val id)))) k t ⦄ := by
  induction fuel generalizing t head items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : items.span.stop ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
    have progress : Full.ArrayProgress (specSource src)
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          depth .enum_member (ctx.enter .type)) := by
      intro p value stop tr valid hit
      exact Full.incremental_progress (r := .enum_member) rfl valid hit
    rw [Full.commaCollect_step progress.comma]
    let child : full.Request := ⟨head.items.span.stop, head.depth,
      {head.context with yield_context := false, await_context := false}⟩
    have hc' : child.context = full.project (ctx.enter .type) := by
      simp only [child, hc]
      rfl
    rw [next, WP.spec_ok]
    apply Delivers.call (Nat.lt_succ_of_le hd.le)
      (ih t child (.Node .EnumMember) (ctx.enter .type) hd
        ((Initial.Context.enter_mode _ _).trans mode) hc' ext.2.1)
    intro r u post
    change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        head.depth.val .enum_member (ctx.enter .type) head.items.span.stop.val) at post
    rw [hd, ← cursor] at post
    obtain ⟨more, reply⟩ := post
    have grow := ext.trans more
    have mode' := mode.trans (congrArg specMode more.1.symm)
    cases r with
    | Err err =>
      cases err with
      | Pending d =>
        simp only [driver.resume, resume_type, resume, after_member, saved]
        exact pending_spec h grow (by rw [reply.2]; rfl)
      | Parse e =>
        cases e
        case Miss =>
          rw [reply.2]
          simp only [driver.resume, resume_type, resume, after_member]
          exact close_spec src s u head ctx items first ident id (key.grow more.2.2.1)
            mode' hc h32 grow (valid.grow more) (by rw [reply.1]; exact ht)
        all_goals
          simp only [driver.resume, resume_type, resume, after_member, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨value, stop, tr, hit, ⟨item, rfl, rfl, span, means⟩, tokens⟩ := reply
      have step := progress hi hit
      have rel : full.NodeRel (specSource src) u item value item.span.stop.val :=
        ⟨rfl, span, means⟩
      rw [hit]
      simp only [driver.resume, resume_type, resume, after_member]
      step with list.comma_at_spec src u head item item.span.stop ctx mode' grow.2.1
        (valid.grow more) rel (cursor ▸ step.1) step.2 as ⟨result, out, answer⟩
      obtain ⟨advanced, post⟩ := answer
      have ext' := grow.trans advanced
      have kept := key.grow (more.trans advanced).2.2.1
      cases result with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        refine ⟨ext', ?_⟩
        cases e
        case Miss => exact False.elim (Full.commaAfterReply_committed post.2)
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok after =>
        obtain ⟨next, last, marks, entry,
          ⟨saved', start', depth', context', trailing, stop', ok⟩, log⟩ := post
        have remaining := Full.commaEntry_remaining progress hi bound hit entry
        have history : out.log.tokens.map specToken =
            s.log.tokens.map specToken ++ (first.append (tr.append marks)).tokens := by
          simp [log, tokens, ht, Initial.Derivation.append]
        rw [entry]
        simp only [Full.prependReply_append, trailing]
        rw [← start']
        cases next.trailingComma with
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (recur out after next (first.append (tr.append marks)) kept
            (context'.trans hc)
            ((congrArg UScalar.val depth').trans hd) (saved'.trans saved) ext' ok history
            (by rw [stop']; exact remaining))
          intro k answer
          rw [WP.spec_ok]
          exact answer
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact close_spec src s out after ctx next (first.append (tr.append marks)) ident id kept
            (mode'.trans (congrArg specMode advanced.1.symm)) (context'.trans hc) h32 ext' ok history

end seedbed_typescript.parser.driver.enumeration
