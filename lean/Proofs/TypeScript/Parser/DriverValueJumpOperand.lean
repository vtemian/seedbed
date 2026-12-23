import Proofs.TypeScript.Parser.DriverStatementFinish
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.ValueJumpRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jump_value

open Spec.TypeScript

structure Ready (src : Slice U8) (s t : full.Parser) (lead : Lead)
    (ctx : Initial.Context) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens
  lo : lead.start.val ≤ lead.q.pos.val
  hi : lead.q.pos.val ≤ (specSource src).length

variable {src : Slice U8} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation}

theorem Ready.implicit_spec (h : Ready src s t lead ctx first) :
    «implicit» src t lead ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.statementFinish (specSource src) ctx
        lead.q.pos.val lead.q.depth.val
        (Full.throwNode ctx lead.start.val (Full.implicitThrowNode ctx lead.q.pos.val))))) next out ⦄ := by
  let n : full.Node := ⟨⟨lead.q.pos, lead.q.pos⟩, lead.q.context, .Identifier⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) n =
      some (Full.implicitThrowNode ctx lead.q.pos.val) := by
    rw [full.decodeNode, ite_eq_left ⟨Nat.le_refl _, h.hi⟩]
    simp only [n, h.context]
    rfl
  rw [«implicit»]
  apply WP.spec_bind (push_spec h.ext.2.1 h.width hd (full.decodeNode_span hd))
  rintro ⟨r, u⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext.trans more, Or.inl size⟩
  apply finish_spec (first := first) _ (h.mode.trans (congrArg specMode more.1.symm))
    h.context h.width (h.ext.trans more) (by rw [log, h.tokens]) h.lo h.hi
  intro out grow stop low high
  have resolved := result.2.2.grow grow.2.2.1
  unfold full.Means at resolved
  rw [full.decodeNode, ite_eq_left ⟨low, high⟩]
  simp [h.context, resolved, Full.throwNode]
  rfl

theorem Ready.operand_spec (h : Ready src s t lead ctx first) :
    operand lead ⦃ next => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.statementValue (specSource src) ctx
        lead.q.depth.val (Full.jumpOperandNode ctx lead.start.val lead.throwing)
        (Full.statementRead (specSource src) ctx lead.q.pos.val
          (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val))))) next t ⦄ := by
  let child := {lead.q with context := {lead.q.context with allow_in := true}}
  have hc : child.context = full.project (ctx.enter .allowIn) := by
    simp only [child, h.context]
    rfl
  rw [operand, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t child (.Node .Expression) (ctx.enter .allowIn) rfl h.mode hc h.ext.2.1)
  intro r u answer
  change dispatch.StagePost (dispatch.CursorValue (specSource src) lead.q.pos.val) t r u
    (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val
      .expression (ctx.enter .allowIn) lead.q.pos.val) at answer
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  have mode := h.mode.trans (congrArg specMode more.1.symm)
  simp only [driver.resume, resume_statement, Full.statementRead]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Full.recoverExpression_miss, Full.statementValue_missing]
        have forget : Initial.prependReply first
            (Full.missingExpressionReply (specSource src) ctx lead.q.pos.val) =
            Full.missingExpressionReply (specSource src) ctx lead.q.pos.val := by
          unfold Full.missingExpressionReply
          split <;> rfl
        rw [forget]
        simp only [resume]
        apply WP.spec_bind (missing_expression_spec src s u ctx lead.q.pos mode grow
          (depth := lead.q.depth.val + 1))
        intro step result
        rw [WP.spec_ok]
        exact result
      all_goals
        simp only [resume, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    simp only [hit, valid.end_eq, Full.recoverExpression, Initial.choiceReply, Full.statementValue,
      Full.import_bind_hit, Full.prependReply_append]
    simp only [resume, unpacked, Std.bind_ok]
    cases lead.throwing <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    all_goals
      let q := {lead.q with pos := item.stop}
      have low := h.lo.trans (valid.lo.trans valid.gap)
      have ht : u.log.tokens.map specToken =
          s.log.tokens.map specToken ++ (first.append tr).tokens := by
        simp [seen, h.tokens, Initial.Derivation.append]
      apply finish_spec (q := q) (first := first.append tr) _ mode h.context h.width grow ht low valid.bound
      intro out ext stop lo hi
      have resolved := valid.node_rel.2.2.grow ext.2.2.1
      unfold full.Means at resolved
      rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
      simp [q, h.context, resolved, full.resolveOptional, Full.jumpOperandNode, Full.returnNode,
        Full.throwNode]
      rfl

theorem Ready.route_spec (h : Ready src s t lead ctx first) (x : token.Token) :
    route src t lead x ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.valueJumpRoute (specSource src) ctx
        lead.start.val lead.q.pos.val lead.q.depth.val lead.throwing (specToken x)
        (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val)))) next out ⦄ := by
  rw [route, Full.valueJumpRoute]
  cases he : lead.throwing with
  | false =>
    simp only [jump.ends_statement_eq, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    cases (Initial.termination .statement 0 (specToken x)).isSome
    · apply WP.spec_bind h.operand_spec
      intro k delivered
      rw [he] at delivered
      rw [WP.spec_ok]
      exact delivered
    · apply finish_spec (q := lead.q) (first := first)
        (Full.returnNode ctx lead.start.val none) h.mode h.context h.width h.ext h.tokens h.lo h.hi
      intro u _ stop low high
      rw [full.decodeNode, ite_eq_left ⟨low, high⟩]
      simp only [h.context]
      rfl
  | true =>
    simp only [yield_expression.preceding_line_break_eq, ↓reduceIte, Std.bind_ok]
    cases (specToken x).precedingLineBreak
    · apply WP.spec_bind h.operand_spec
      intro k delivered
      rw [he] at delivered
      rw [WP.spec_ok]
      exact delivered
    · exact h.implicit_spec

end seedbed_typescript.parser.driver.jump_value
