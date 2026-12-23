import Proofs.TypeScript.Parser.DriverMemberLook
import Proofs.TypeScript.Parser.DriverList
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverOptionalPlan
import Spec.TypeScript.Full.MemberListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_members

open Spec.TypeScript
open list (Head)

abbrev readMember (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) depth .type_member ctx

private theorem rest_spec (src : Slice U8) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (start pos : Nat) (values : List Full.Node) (first : Initial.Derivation) (depth fuel : Nat)
    (h : s.log.Valid) (ih : Children src depth) (hm : ctx.mode = specMode s.mode)
    (hc : head.context = full.project ctx) (hd : head.depth.val = depth)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ⟨⟨start, pos⟩, values, false⟩)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - pos < fuel) :
    request src t.mode head ⦃ k => Delivers src (depth + 1)
      (relatedPost (dispatch.MembersValue (specSource src)) s (Initial.prependReply first
        (Full.memberRest (specSource src) ctx (readMember src ctx depth) start pos values fuel)))
      k t ⦄ := by
  induction fuel generalizing t head pos values first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : pos = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : pos ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
    have progress : ∀ {v q tr}, Full.memberRead (specSource src) ctx (readMember src ctx depth)
        pos = .hit v q tr → pos < q := by
      intro v q tr hit
      unfold Full.memberRead at hit
      split at hit
      · exact (Full.incremental_progress (r := .type_member) rfl hi hit).1
      · contradiction
    rw [Full.memberRest, Full.decoratorRest_succ _ _ _ _ _ progress]
    simp only [request, member_look.ahead_eq src t.mode ctx _ mode, Std.bind_ok, ← cursor,
      Full.memberRead]
    cases Full.memberAhead (specSource src) ctx pos with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, _, pos, first.append {}, rfl, ⟨head.items, rfl, Or.inl ⟨cursor, valid.rel.2⟩⟩,
        by simp [ht, Initial.Derivation.append]⟩
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      let q : full.Request := ⟨head.items.span.stop, head.depth, head.context⟩
      apply Delivers.call (Nat.lt_succ_of_le hd.le)
        (ih t q (.Node .TypeMember) ctx hd mode hc ext.2.1)
      intro r u post
      change dispatch.StagePost (NodeValue (specSource src)) t r u
        (readMember src ctx head.depth.val head.items.span.stop.val) at post
      rw [hd, ← cursor] at post
      obtain ⟨more, reply⟩ := post
      have grow := ext.trans more
      simp only [resume, resume_signature, after_item]
      cases r with
      | Err err =>
        cases err with
        | Pending target =>
          simp only [saved]
          exact optional.pending_post h grow (by rw [reply.2]; rfl)
        | Parse e =>
          cases e <;> rw [WP.spec_ok] <;> apply Delivers.done <;> refine ⟨grow, ?_⟩
          case Miss =>
            rw [reply.2]
            exact ⟨_, pos, first.append {}, rfl,
              ⟨head.items, rfl, Or.inl ⟨cursor, (valid.grow more).rel.2⟩⟩,
              by simp [reply.1, ht, Initial.Derivation.append]⟩
          case TooLarge => exact reply
          all_goals rw [reply]; rfl
      | Ok x =>
        obtain ⟨node, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, tokens⟩ := reply
        have advance := Full.incremental_progress (r := .type_member) rfl hi hit
        have remaining := Full.access_remaining bound advance.1 advance.2
        rw [hit]
        simp only [Full.prependReply_append]
        step with list.append_spec src u head item item.span.stop false (valid.grow more) means
          (cursor ▸ advance.1) advance.2 as ⟨after, saved', _, depth', context', _, ok⟩
        apply WP.spec_bind (recur u after item.span.stop.val (values ++ [node]) (first.append tr)
          (context'.trans hc) ((congrArg UScalar.val depth').trans hd) (saved'.trans saved)
          grow ok (by simp [tokens, ht, Initial.Derivation.append]) remaining)
        intro k result
        rw [WP.spec_ok]
        exact result

private theorem empty_prefix {α : Type} (reply : Initial.Reply α) :
    Initial.prependReply {} reply = reply := by
  cases reply <;> rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let k ← start src s q; ok (k, s)) ⦃ k t => Delivers src (q.depth.val + 1)
      (relatedPost (dispatch.MembersValue (specSource src)) s
        (Initial.run (Full.incremental Full.driverRules) (specSource src)
          (q.depth.val + 1) .type_member_list ctx q.pos.val)) k t ⦄ := by
  let head : Head := ⟨s.log.live, q.pos, q.depth, q.context,
    ⟨⟨q.pos, q.pos⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
  rw [Full.run_incremental_type_member_list (extra := Full.driverRules) q.depth.val rfl]
  simp only [start, trace.Trace.checkpoint, list.begin_eq, Std.bind_ok]
  by_cases valid : q.pos.val ≤ (specSource src).length
  · have ready := Head.Valid.initial (specSource src) s s.log.live q.pos q.depth q.context
      q.pos (Nat.le_refl _) valid
    have tail := rest_spec src s s head ctx q.pos.val q.pos.val [] {} q.depth.val
      ((specSource src).length - q.pos.val + 1) h ih hm hc rfl rfl (.refl h) ready
      (by simp) (Nat.lt_succ_self _)
    rw [empty_prefix] at tail
    apply WP.spec_bind tail
    intro k started
    rw [WP.spec_ok]
    exact Delivers.tagged _ _ _ started
  · have past := Nat.lt_of_not_ge valid
    have miss := Full.memberAhead_past (ctx := ctx) past
    simp only [request, member_look.ahead_eq src s.mode ctx _ hm, miss, Std.bind_ok,
      Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Full.memberRest, Full.decoratorRest,
      Initial.gather, Full.memberRead, Initial.markReply]
    apply Delivers.done
    exact ⟨.refl h, _, q.pos.val, _, rfl, ⟨_, rfl, Or.inr ⟨past, rfl, rfl, rfl, rfl, rfl⟩⟩,
      by simp⟩

end seedbed_typescript.parser.driver.type_members
