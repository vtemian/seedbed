import Proofs.TypeScript.Parser.DriverMissing
import Proofs.TypeScript.Parser.DriverPower
import Proofs.TypeScript.Parser.DriverTypeParameterComplete
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter

open Spec.TypeScript

private theorem finish_hit (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (front : Full.TypeParamLead) (first : Initial.Derivation)
    (keyword look : token.Token) (p : full.Parsed) (v : Full.Node) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : head.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.q.depth.val)
    (ext : full.Extends s t) (saved : head.saved = s.log.live)
    (valid : type_parameter_name.Valid src.spec t head.lead front head.lead.stop.val)
    (means : full.Means src.spec t p.id v)
    (lo : head.lead.start.val ≤ p.span.stop.val) (hi : p.span.stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries =
      trace.view s.log.entries ++ (first.observed ++ Full.HintReport.atom (specToken keyword) ++ tr.observed)) :
    finish src t ⟨head, keyword.span.stop, look.span.start, look.kind⟩ (.Ok (.Node p)) ⦃ next u =>
      Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
        (Full.typeParamOperand src.spec ctx front head.lead.stop.val
          (specToken keyword) (specToken look) (readType src head ctx)
          (.hit v p.span.stop.val tr)))) next u ⦄ := by
  simp only [finish, Full.typeParamOperand]
  apply WP.spec_bind (reader.scan_doc_spec src p.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok next =>
    let marks := Full.typeParamTrace "expression" head.lead.stop.val (specToken keyword)
      p.span.stop.val tr
    have expr : full.resolveOptional (full.decode src.spec t.nodes.val) (some p.id) =
        some (some v) := by
      unfold full.Means at means
      rw [full.resolveOptional, means]
      rfl
    have done := complete_spec src s t head ctx front none (some p.id) (some (.inr v))
      p.span.stop next (first.append marks) hm hc h h32 ih ext saved valid rfl expr lo hi
        (by simpa [marks, Full.typeParamTrace] using ht) hs.symm
    simp only [specScan, kind_eq, decide_eq_true_eq, power.allows_eq, ← hm, Std.bind_ok,
      show (specToken next).kind = specTokenKind next.kind by rfl,
      show (specToken look).kind = specTokenKind look.kind by rfl,
      show specTokenKind .Power = .power by rfl]
    by_cases op : specTokenKind next.kind = .power
    case neg =>
      simp [op, Full.prependReply_append]
      exact done
    cases allowed : Full.allowsPower ctx.mode (specTokenKind look.kind) with
    | true =>
      simp [op, Full.prependReply_append]
      exact done
    | false =>
      simp [op, failed]
      exact Delivers.done ⟨ext, rfl⟩

theorem call_operand (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (front : Full.TypeParamLead) (first : Initial.Derivation)
    (keyword look : token.Token) (hm : ctx.mode = specMode t.mode)
    (hc : head.q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src head.q.depth.val) (ext : full.Extends s t) (saved : head.saved = s.log.live)
    (valid : type_parameter_name.Valid src.spec t head.lead front head.lead.stop.val)
    (ht : trace.view t.log.entries =
      trace.view s.log.entries ++ (first.observed ++ Full.HintReport.bare [specToken keyword]))
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes head.lead.stop.val .normal = .ok (specToken keyword))
    (seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes keyword.span.stop.val .normal = .ok (specToken look)) :
    Delivers src (head.q.depth.val + 1) (nodePost src s (Initial.prependReply first
      (Full.typeParamOperand src.spec ctx front head.lead.stop.val
        (specToken keyword) (specToken look) (readType src head ctx)
        (Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val
          .unary_expression ctx keyword.span.stop.val))))
      (.Call (.Node .UnaryExpression) { head.q with pos := keyword.span.stop }
        (.Types (.TypeBound ⟨head, keyword.span.stop, look.span.start, look.kind⟩))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t { head.q with pos := keyword.span.stop } (.Node .UnaryExpression) ctx rfl hm hc ext.2.1)
  intro r u post
  change dispatch.StagePost (NodeValue src.spec) t r u
    (Full.Read.run (Full.incremental Full.driverRules) src.spec head.q.depth.val
      .unary_expression ctx keyword.span.stop.val) at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have mode := hm.trans (congrArg specMode more.1.symm)
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_type, finish, saved]
      exact pending_spec h grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, resume_type, finish, WP.spec_ok]
      case Miss =>
        rw [reply.2]
        apply WP.spec_bind (missing_expression_spec src s u ctx keyword.span.stop mode grow
          (depth := head.q.depth.val + 1))
        intro next done
        rw [Full.missingExpressionReply, seen] at done
        rw [WP.spec_ok]
        exact done
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, _, means⟩, tokens⟩ := reply
    have bounds : head.lead.stop.val ≤ keyword.span.stop.val ∧
        keyword.span.stop.val ≤ src.spec.bytes.length := (reader.scan_valid hs).1.1.bounds
    have progress := Full.Read.incremental_progress (r := .unary_expression) rfl bounds.2 hit
    rw [hit]
    simp only [resume, resume_type]
    exact finish_hit src s u head ctx front first keyword look p v tr mode hc h h32 ih grow saved
      (valid.grow more.2.2.1) means (valid.bounds.1.trans (bounds.1.trans progress.1.le))
      progress.2 (by simp [tokens, ht])

end seedbed_typescript.parser.driver.type_parameter
