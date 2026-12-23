import Proofs.TypeScript.Parser.DriverPowerRight
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.power

open Spec.TypeScript

private theorem allows_eq (mode : token.Mode) (k : token.TokenKind) :
    allows mode k = ok (Full.allowsPower (specMode mode) (specTokenKind k)) := by
  simp only [allows, kind_eq, kind_ne, Std.bind_ok]
  cases k <;> simp only [unary.unary_op, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    first | rfl | (cases mode <;> rfl)

private theorem after_base_spec (src : Slice U8) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (first : token.Token) (left : full.Parsed) (a : Full.Node)
    (tr : Initial.Derivation) (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    after_base src t ⟨s.log.live, q, first.span.start, first.kind⟩ (.Ok (.Node left)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.prependReply tr (Full.powerRest (specSource src) ctx (specToken first) a
          left.span.stop.val (Initial.run (Full.incremental Full.driverRules)
            (specSource src) q.depth.val .exponentiation_expression ctx)))) next u ⦄ := by
  simp only [after_base, Full.powerRest]
  apply WP.spec_bind (scanner.scan_correct src left.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, rfl⟩
  | Ok x =>
    have scan : Initial.scan (specSource src) left.span.stop.val .normal ctx.mode =
        .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show specTokenKind x.kind = (specToken x).kind by rfl,
      show specTokenKind .Power = .power by rfl]
    by_cases op : (specToken x).kind = .power
    case neg =>
      simp only [ite_eq_right op, ↓reduceIte, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, a, left.span.stop.val, tr.append {}, rfl, ⟨left, rfl, rel⟩, ?_⟩
      simp [Initial.Derivation.append, ht]
    have advance := Initial.scan_progress scan (by rw [op]; decide)
    simp only [ite_eq_left op, Bool.false_eq_true, ↓reduceIte, allows_eq, ← hm, Std.bind_ok,
      show (specToken first).kind = specTokenKind first.kind by rfl]
    by_cases allowed : Full.allowsPower ctx.mode (specTokenKind first.kind) = true
    case neg =>
      simp only [ite_eq_right allowed, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    simp only [ite_eq_left allowed]
    have record := binary.record_operator_spec ctx .power ext.2.1 h32 scan op
    rw [← hc] at record
    step with record as ⟨r, u, answer⟩
    obtain ⟨more, post⟩ := answer
    have grow := ext.trans more
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case TooLarge => exact post
      case Miss => cases post.2
      all_goals cases post
    | Ok operator =>
      obtain ⟨_, _, _, hit, opRel, recorded⟩ := post
      cases hit
      rw [WP.spec_ok]
      exact call_right src s u q ctx left operator a tr x
        (hm.trans (congrArg specMode more.1.symm)) hc h h32 ih grow (rel.grow more) opRel advance
        (by simp [recorded, ht])

private theorem bind_first {a : Full.Node} {q : Nat} {tr : Initial.Derivation}
    {k : Full.Node → Nat → Initial.Reply Full.Node} :
    Initial.bindReply (.hit a q tr) k = Initial.prependReply tr (k a q) := by
  rw [Initial.bindReply]
  cases k a q <;> rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start src s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .exponentiation_expression ctx q.pos.val)) next t ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (scanner.scan_correct src q.pos .Normal s.mode)
  simp only [specGoal, ← hm] at hs
  rw [Full.run_incremental_exponentiation_expression _ rfl, Full.powerReply, ← hs]
  cases item with
  | Err e =>
    simp only [start, eq, failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok first =>
    simp only [start, eq, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok, specScan]
    apply Delivers.call (Nat.lt_succ_self _)
      (ih s q (.Node .UnaryExpression) ctx rfl hm hc h)
    intro r t answer
    change dispatch.StagePost (NodeValue (specSource src)) s r t
      (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val
        .unary_expression ctx q.pos.val) at answer
    obtain ⟨ext, reply⟩ := answer
    cases r with
    | Err err =>
      simp only [resume, after_base, WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
      cases err with
      | Pending d => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      | Parse e =>
        cases e
        case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
    | Ok x =>
      obtain ⟨a, _, tr, hit, ⟨left, rfl, rfl, span, means⟩, tokens⟩ := reply
      let marked := { tr with marks :=
        ⟨.exponentiation_expression, "unary", q.pos.val, left.span.stop.val⟩ :: tr.marks }
      rw [resume, hit, Initial.markReply, bind_first]
      exact after_base_spec src s t q ctx first left a marked
        (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext ⟨rfl, span, means⟩ tokens

end seedbed_typescript.parser.driver.power
