import Proofs.TypeScript.Parser.DriverStatementFinish
import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.DriverParenBody
import Spec.TypeScript.Full.ExpressionStatementRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.expression_statement

open Spec.TypeScript

private theorem allowed_eq (k : token.TokenKind) :
    allowed k = ok (Full.statementToken (specTokenKind k)) := by
  cases k <;> simp only [allowed, Std.bind_ok] <;> rfl

private theorem lead_eq (src : Slice U8) (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (hm : ctx.mode = specMode mode) :
    lead src mode (full.project ctx) first =
      ok (Full.expressionStatementLead (specSource src) ctx (specToken first)) := by
  simp only [lead, allowed_eq, show (full.project ctx).allow_in = ctx.flags.allowIn by rfl,
    yield_expression.expression_start_eq src mode ctx first hm, arrow_probe.name_eq ctx,
    paren_arrow.colon_eq src mode first.span.stop ctx hm, Std.bind_ok, Full.expressionStatementLead,
    Full.statementLabel, show (specToken first).kind = specTokenKind first.kind by rfl,
    show (specToken first).span.stop = first.span.stop.val by rfl]
  cases Full.statementToken (specTokenKind first.kind) <;>
    cases Full.startsExpressionAt (specSource src) ctx (specToken first) <;>
      cases Full.arrowName ctx (specTokenKind first.kind) <;>
        simp [Std.bind_ok]

private theorem child_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.statementValue (specSource src) ctx q.depth.val (Full.statementExpressionNode ctx)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
          .expression (ctx.enter .allowIn) q.pos.val)))
      (.Call (.Node .Expression) {q with context := {q.context with allow_in := true}}
        (.Statements (.Expression q))) s := by
  let child := {q with context := {q.context with allow_in := true}}
  have hc' : child.context = full.project (ctx.enter .allowIn) := by
    simp only [child, hc]
    rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s child (.Node .Expression) (ctx.enter .allowIn) rfl hm hc' h)
  intro r t answer
  change dispatch.StagePost (dispatch.CursorValue (specSource src) q.pos.val) s r t
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
      .expression (ctx.enter .allowIn) q.pos.val) at answer
  obtain ⟨ext, post⟩ := answer
  simp only [driver.resume, resume_statement, Full.statementValue]
  cases r with
  | Err err =>
    simp only [resume, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have limits := valid.node_rel.2.2.bounds
    rw [valid.node_rel.2.1] at limits
    rw [hit, valid.end_eq, Full.import_bind_hit]
    simp only [resume, unpacked, Std.bind_ok]
    apply jump_value.finish_spec (q := {q with pos := item.stop}) (first := tr)
      (Full.statementExpressionNode ctx v) (hm.trans (congrArg specMode ext.1.symm))
      hc h32 ext tokens (limits.1.trans valid.gap) valid.bound
    intro out grow stop low high
    have resolved := valid.node_rel.2.2.grow grow.2.2.1
    unfold full.Means at resolved
    rw [full.decodeNode, ite_eq_left ⟨low, high⟩]
    simp [hc, resolved, Full.statementExpressionNode, valid.node_rel.2.1]
    rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .expression_statement ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_expression_statement _ rfl, Full.expressionStatementReply, start]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have eq := lead_eq src s.mode ctx x hm
    rw [← hc] at eq
    simp only [specScan, eq, Std.bind_ok]
    cases Full.expressionStatementLead (specSource src) ctx (specToken x) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
    · exact Delivers.done ⟨.refl h, rfl, rfl⟩
    · exact (child_spec src s q ctx hm hc h h32 ih).tagged _ _ _

end seedbed_typescript.parser.driver.expression_statement
