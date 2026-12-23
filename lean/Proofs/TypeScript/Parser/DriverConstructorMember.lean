import Proofs.TypeScript.Parser.DriverConstructorTail
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.constructor

open Spec.TypeScript

theorem after_member_spec (src : Slice U8) (s t u : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (kw : token.Token) (r : Reply)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens ++ [kw])
    (bounds : kw.span.start.val ≤ kw.span.stop.val ∧ kw.span.stop.val ≤ (specSource src).length)
    (post : dispatch.StagePost (NodeValue (specSource src)) t r u
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .member_expression ctx kw.span.stop.val)) :
    after_member src u ⟨s.log.live, q, kw.span⟩ r ⦃ next out =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.bindReply
          (Initial.markReply .new_expression "constructor" q.pos.val
            (Initial.prependReply {tokens := [specToken kw]}
              (Initial.bindReply
                (Initial.cutReply kw.span.stop.val
                  (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
                    .member_expression ctx kw.span.stop.val))
                (Full.constructorFinish (specSource src) ctx (specToken kw)))))
          (Full.constructReply ctx (Initial.run (Full.incremental Full.driverRules)
            (specSource src) q.depth.val .arguments ctx)))) next out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_member]
      apply pending_spec h grow
      rw [reply.2]
      rfl
    | Parse e =>
      cases e <;> simp only [after_member, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨ctor, rfl, rel⟩, tokens⟩ := reply
    have step := Full.incremental_progress (r := .member_expression) rfl bounds.2 hit
    have span := And.intro (bounds.1.trans step.1.le) step.2
    rw [rel.1] at span
    have mode := hm.trans (congrArg specMode grow.1.symm)
    rw [hit, rel.1]
    simp only [after_member, Initial.cutReply, Initial.bindReply, Full.constructorFinish]
    apply WP.spec_bind (scanner.scan_correct src ctor.span.stop .Normal u.mode)
    intro item hi
    simp only [specGoal, ← mode] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨grow, rfl⟩
    | Ok right =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show (specToken right).kind = specTokenKind right.kind by rfl,
        show specTokenKind .QuestionDot = .questionDot by rfl]
      by_cases chain : specTokenKind right.kind = .questionDot
      · simp only [ite_eq_left chain, failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨grow, rfl⟩
      simp only [ite_eq_right chain, WP.spec_ok]
      let head := (Initial.Derivation.mk [specToken kw] []).append (tr.append {})
      let first := { head with marks :=
        ⟨.new_expression, "constructor", q.pos.val, ctor.span.stop.val⟩ :: head.marks }
      exact call_arguments src s u q ctx kw ctor v first mode hc h h32 ih grow span rel.2.2
        (by simp [tokens, ht, first, head, Initial.Derivation.append])

end seedbed_typescript.parser.driver.constructor
