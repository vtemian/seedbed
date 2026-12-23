import Proofs.TypeScript.Parser.DriverBinaryPublish
import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.PowerRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.power

open Spec.TypeScript

theorem call_right (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left operator : full.Parsed) (a : Full.Node)
    (first : Initial.Derivation) (x : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (opRel : full.NodeRel (specSource src) t operator
      (Full.BinaryOp.node ctx .power (specSpan x.span)) x.span.stop.val)
    (advance : left.span.stop.val < x.span.stop.val ∧ x.span.stop.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens ++ [specToken x]) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.prependReply first (Full.powerRight ctx a left.span.stop.val (specToken x)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .exponentiation_expression ctx x.span.stop.val))))
      (.Call (.Node .ExponentiationExpression) { q with pos := operator.span.stop }
        (.PowerRight ⟨s.log.live, q.context, left, operator⟩)) t := by
  let child := { q with pos := operator.span.stop }
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t child (.Node .ExponentiationExpression) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue (specSource src)) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .exponentiation_expression ctx operator.span.stop.val) at post
  rw [← opRel.1] at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, right]
      apply pending_spec h grow
      rw [reply.2]
      rfl
    | Parse e =>
      cases e <;> simp only [resume, right, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss =>
        rw [reply.2]
        change Initial.Reply.fail (α := Full.Node) (.syntaxError x.span.stop.val) =
          .fail (.syntaxError operator.span.stop.val)
        rw [opRel.1]
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨b, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
    have step := Full.incremental_progress (r := .exponentiation_expression) rfl advance.2 hit
    have lo := rel.2.2.bounds.1
    rw [rel.2.1] at lo
    have rhs : full.NodeRel (specSource src) u p b p.span.stop.val := ⟨rfl, span, means⟩
    rw [hit]
    simp only [resume, right, cursor.unpack, Std.bind_ok, hc, cursor.publish, publish, Std.bind_assoc,
      Full.powerRight, Initial.cutReply, Initial.prependReply]
    apply WP.spec_bind (binary.push_binary_spec ctx grow.2.1 h32 (rel.grow more) (opRel.grow more)
      rhs (lo.trans (advance.1.trans step.1).le))
    rintro ⟨added, out⟩ ⟨bigger, same, built⟩
    rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
    · simp only [failed, Std.bind_ok]
      erw [Std.bind_ok]
      change (do let next ← cursor.carry (.Done (.Err (.Parse .TooLarge))) p.span.stop; ok (next, out)) ⦃ _ ⦄
      simp only [cursor.carry, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨grow.trans bigger, Or.inl size⟩
    have sameStop : node.span.stop = p.span.stop := UScalar.eq_of_val_eq valid.1.symm
    erw [Std.bind_ok]
    change (do let next ← cursor.done ⟨node, p.span.stop⟩; ok (next, out)) ⦃ _ ⦄
    simp only [cursor.done, ite_eq_left sameStop, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, ⟨node, rfl, valid⟩, ?_⟩
    simp [same, tokens, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.power
