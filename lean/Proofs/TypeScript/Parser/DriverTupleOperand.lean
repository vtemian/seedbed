import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverTupleFinish
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {pre : Full.TuplePrefix} {first : Nat → Initial.Derivation}

private theorem request_eq : request head =
    ok (.Call (.Node head.shape.rule) head.inner (.Types (.TupleOperand head))) := by
  cases shape : head.shape <;> simp only [request, shape, Shape.rule, Std.bind_ok] <;>
    rw [← shape] <;> rfl

private theorem boundary_eq (k : token.TokenKind) : boundary k =
    ok (specTokenKind k == .rightBracket || specTokenKind k == .comma) := by
  cases k <;> simp only [boundary, kind_eq, Std.bind_ok] <;> rfl

private theorem Ready.request_spec [src.Fresh] (a : Ready src s t head ctx pre first) :
    Delivers src (head.inner.depth.val + 1)
      (cursorPost src head.inner.pos.val s (pre.apply ctx head.inner.pos.val first (read src head ctx)))
      (.Call (.Node head.shape.rule) head.inner (.Types (.TupleOperand head))) t := by
  have plain : nodeLike head.shape.rule = true := by cases head.shape <;> rfl
  have strict : Full.ranks.strict (rule.decode (.Node head.shape.rule)) = true := by
    cases head.shape <;> rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children.cursorNode (q := head.inner) head.shape.rule plain a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec head.inner.pos.val) t r u (read src head ctx) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_operand, a.saved]
      exact cursor_pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_operand, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := reply
    have progress := nodeProgress (d := head.inner.depth.val) (ctx := ctx) head.shape.rule
      strict a.bounds.2 hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel progress.1.le
    rw [hit, valid.end_eq]
    simp only [after_operand, unpack, Std.bind_ok]
    exact a.finish_cursor_spec u item v tr more valid tokens

private theorem Ready.missing_spec [src.Fresh] (a : Ready src s t head ctx pre first) :
    missing t head ⦃ next u => Delivers src (head.inner.depth.val + 1)
      (cursorPost src head.inner.pos.val s (pre.apply ctx head.inner.pos.val first
        (.hit (Full.Node.missingType ctx head.inner.pos.val) head.inner.pos.val {}))) next u ⦄ := by
  let pos := head.inner.pos
  let hole : full.Node := ⟨⟨pos, pos⟩, head.inner.context, .MissingTypeReference⟩
  have decode : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      hole = some (Full.Node.missingType ctx pos.val) := by
    rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) a.bounds.2)]
    simp only [hole, a.context]
    rfl
  unfold missing
  apply WP.spec_bind (driver.push_spec a.ext.2.1 a.wide decode rfl)
  rintro ⟨r, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    exact Delivers.done ⟨a.ext.trans more, Or.inl size⟩
  have stop : head.inner.pos.val = p.span.stop.val := built.1
  have finish := a.finish_spec u p (Full.Node.missingType ctx head.inner.pos.val)
    {} more ⟨rfl, built.2⟩ stop.le (by simp [same])
  rw [← stop] at finish
  exact finish

theorem Ready.operand_spec [src.Fresh] (a : Ready src s t head ctx pre first) :
    operand src t head ⦃ next u => Delivers src (head.inner.depth.val + 1)
      (cursorPost src head.inner.pos.val s (pre.apply ctx head.inner.pos.val first (Full.tupleOperandReply
        src.spec ctx head.inner.pos.val (read src head ctx)))) next u ⦄ := by
  have probe : head.inner.context.type_probe = ctx.flags.typeProbe := by rw [a.context]; rfl
  rw [operand, Full.tupleOperandReply, probe]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, request_eq, Std.bind_ok, WP.spec_ok]
    exact a.request_spec
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src head.inner.pos .Normal t.mode)
    intro item hs
    simp only [specGoal, ← a.mode] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨a.ext, rfl⟩
    | Ok next =>
      simp only [specScan, boundary_eq, Std.bind_ok,
        show (specToken next).kind = specTokenKind next.kind by rfl]
      split
      · exact a.missing_spec
      · simp only [request_eq, Std.bind_ok, WP.spec_ok]
        exact a.request_spec

theorem rest_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    rest src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .rest_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_rest_type _ rfl, Full.restReply, rest]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Ellipsis = .ellipsis by rfl]
    by_cases hk : specTokenKind x.kind = .ellipsis
    case neg =>
      simp only [ite_eq_right hk, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte, trace.Trace.checkpoint, Std.bind_ok]
    step with trace.Trace.push_entries s.log x h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    let head : Head := ⟨s.log.live, {q with pos := x.span.stop}, x.span.start, .Rest⟩
    have ready : Ready src s { s with log } head ctx (.rest x.span.start.val)
        (Full.restPrefix q.pos.val (specToken x)) :=
      ⟨hm, hc, h, h32, ih, full.Extends.append_log hv ht, rfl, bounds, rfl,
        fun _ => by simp [ht, Full.restPrefix]⟩
    apply WP.spec_mono ready.operand_spec
    rintro ⟨next, t⟩ started
    exact started.weaken_cursor (reader.scan_valid (t := specToken x) hs.symm).1.1.bounds.1

end seedbed_typescript.parser.driver.tuple
