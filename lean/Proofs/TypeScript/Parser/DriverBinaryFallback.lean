import Proofs.TypeScript.Parser.DriverBinaryCast
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

private theorem is_in (op : Full.BinaryOp) :
    decide (op.token = .kwIn) = (op == .kwIn) := by
  cases op <;> rfl

private theorem is_instanceof (op : Full.BinaryOp) :
    decide (op.token = .kwInstanceof) = (op == .kwInstanceof) := by
  cases op <;> rfl

theorem escaped_eq (l : Level) (x : token.Token) (op : Full.BinaryOp)
    (hk : specTokenKind x.kind = op.token) :
    escaped l x = ok (Full.operatorEscaped (rule.decode (.Node l.rule)) op (specToken x)) := by
  cases l
  case Relational =>
    change escaped .Relational x = ok (op.escaped (specToken x))
    simp only [escaped, kind_eq, hk, Std.bind_ok, ↓reduceIte, Full.BinaryOp.escaped,
      show specTokenKind .KwIn = .kwIn by rfl, show specTokenKind .KwInstanceof = .kwInstanceof by rfl,
      show (specToken x).flags.fixed = x.flags.fixed by rfl,
      show (specToken x).flags.braced = x.flags.braced by rfl, is_in, is_instanceof]
    cases (op == .kwIn) <;> cases (op == .kwInstanceof) <;> cases x.flags.fixed <;> rfl
  all_goals
    simp only [escaped, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem assertion_eq (l : Level) (x : token.Token) :
    assertion l x = ok ((Full.operatorAssertion (rule.decode (.Node l.rule)) (specToken x)).map
      encodeAssertion) := by
  cases l
  case Relational =>
    simp only [assertion, yield_expression.preceding_line_break_eq, Std.bind_ok, ↓reduceIte,
      Full.operatorAssertion, show rule.decode (.Node Level.Relational.rule) = .relational by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases (specToken x).precedingLineBreak
    · simp only [kind_eq, Std.bind_ok, decide_eq_true_eq]
      generalize specTokenKind x.kind = k
      cases k <;> rfl
    · rfl
  all_goals
    simp only [assertion, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem fallback_spec (src : reader.Input) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : cursor.Read) (a : Full.Node) (first : Initial.Derivation)
    (x : token.Token) (start depth fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src depth) (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (rel : left.Valid src.spec start t a left.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : src.spec.bytes.length - left.stop.val < fuel + 1)
    (scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes left.stop.val .normal = .ok (specToken x))
    (nextTail : OuterTail src s head ctx start depth fuel) :
    fallback t head left x ⦃ next u => Delivers src (depth + 1) (cursorPost src start s
      (Initial.prependReply first (Full.operatorFallback (rule.decode (.Node head.level.rule))
        src.spec ctx (Full.Read.run (Full.incremental Full.driverRules) src.spec depth)
        a left.stop.val (specToken x) (fun v q => Full.operatorRest src.spec ctx depth
          (head.level.ops ctx) (nodeRun src.spec depth head.level.operand ctx)
          v q fuel)))) next u ⦄ := by
  simp only [fallback, assertion_eq, Std.bind_ok, Full.operatorFallback]
  cases selected : Full.operatorAssertion (rule.decode (.Node head.level.rule)) (specToken x) with
  | none =>
    simp only [Option.map]
    apply WP.spec_bind rel.done_spec
    rintro k ⟨value, rfl, related⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, a, left.stop.val, first.append {}, rfl, related, ?_⟩
    simp [Initial.Derivation.append, ht]
  | some kind =>
    simp only [Option.map, show (specToken x).flags.fixed = x.flags.fixed by rfl,
      show (specToken x).flags.braced = x.flags.braced by rfl]
    cases x.flags.fixed
    case true =>
      simp [failed]
      exact Delivers.done ⟨ext, rfl⟩
    cases x.flags.braced
    case true =>
      simp [failed]
      exact Delivers.done ⟨ext, rfl⟩
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec t.log x ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, pushed⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    simp only [WP.spec_ok]
    let w := { t with log }
    let child : full.Request := ⟨x.span.stop, head.depth, head.context⟩
    have written : full.Extends t w := full.Extends.append_log hv pushed
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have children : Children src head.depth.val := hd.symm ▸ ih
    apply Delivers.call (Nat.lt_succ_of_le hd.le)
      (children.cursorNode (s := w) (q := child) .«Type» rfl mode hc hv)
    intro result u post
    change dispatch.StagePost (dispatch.CursorValue src.spec x.span.stop.val) w result u
      (Full.Read.run (Full.incremental Full.driverRules) src.spec head.depth.val
        .type ctx (specToken x).span.stop) at post
    rw [hd] at post
    obtain ⟨more, reply⟩ := post
    have grow := written.trans more
    have all := ext.trans grow
    cases result with
    | Err err =>
      cases err with
      | Pending target =>
        simp only [resume, resume_binary, binary.cast, saved]
        exact cursor_pending_spec (target := target) h all (by rw [reply.2]; rfl)
      | Parse e =>
        cases e <;> simp only [resume, resume_binary, binary.cast, failed, Std.bind_ok, WP.spec_ok]
        all_goals
          apply Delivers.done
          refine ⟨all, ?_⟩
        case TooLarge => exact reply
        case Miss => rw [reply.2]; rfl
        all_goals rw [reply]; rfl
    | Ok value =>
      obtain ⟨ty, _, tr, hit, ok, tokens⟩ := reply
      obtain ⟨p, unpacked, rhs⟩ := cursor.unpack_spec ok (Full.Read.run_hit_le hit)
      have remaining := Full.assertion_remaining bound scan selected hit
      have scanLe := (reader.scan_valid scan).1.1.bounds.1
      have lo := rel.start_le.trans (scanLe.trans rhs.lo)
      have root := (rel.lo.trans rel.gap).trans scanLe
      let last := Full.assertionTrace kind left.stop.val (specToken x) p.stop.val tr
      have history : u.log.tokens.map specToken =
          s.log.tokens.map specToken ++ (first.append last).tokens := by
        rw [tokens]
        simp [w, pushed, ht, last, Full.assertionTrace, Initial.Derivation.append]
      rw [rhs.end_eq] at remaining
      rw [hit, rhs.end_eq]
      simp only [resume, resume_binary, Initial.cutReply, Full.prependReply_append]
      exact cast_hit src s u head ctx left.node a kind x.span.stop value p ty (first.append last)
        start depth fuel h h32 ih hm hc hd saved all (rel.node_rel.grow grow) unpacked
        rhs.normalized lo root history remaining nextTail

end seedbed_typescript.parser.driver.binary
