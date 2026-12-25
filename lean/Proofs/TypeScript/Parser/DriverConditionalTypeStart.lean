import Proofs.TypeScript.Parser.DriverConditionalTypeBody
import Proofs.TypeScript.Parser.DriverCursorCut
import Spec.TypeScript.Full.TypeSeriesRun
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.conditional_type

open Spec.TypeScript

private theorem keep_check {src : reader.Input} [src.Fresh] {s t : full.Parser} {check : cursor.Read}
    {a : Full.Node} {first : Initial.Derivation} {d pos : Nat} (ext : full.Extends s t)
    (rel : check.Valid src.spec pos t a check.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed) :
    (do let next ← cursor.done check; ok (next, t)) ⦃ next u =>
      Delivers src d (cursorPost src pos s (Initial.prependReply first (.hit a check.stop.val {})))
        next u ⦄ := by
  apply WP.spec_bind rel.done_spec
  rintro next ⟨x, rfl, result⟩
  rw [WP.spec_ok]
  apply Delivers.done
  refine ⟨ext, a, check.stop.val, first.append {}, rfl, result, ?_⟩
  simp [ht]

private theorem after_check_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (check : cursor.Read) (a : Full.Node) (first : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (x : dispatch.Value) (unpacked : cursor.unpack x = ok (some check))
    (rel : check.Valid src.spec q.pos.val t a check.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed) :
    after_check src t s.log.live q (.Ok x) ⦃ next u =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
        (Initial.prependReply first (Full.conditionalTypeRest src.spec ctx
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
          a check.stop.val))) next u ⦄ := by
  have allow : q.context.allow_conditional_type = ctx.flags.allowConditionalType := by
    rw [hc]; rfl
  simp only [after_check, unpacked, Std.bind_ok, Full.conditionalTypeRest, Full.conditionalExtendsReply, allow]
  cases ctx.flags.allowConditionalType with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact keep_check ext rel ht
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src check.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok kw =>
      have bounds := (reader.scan_valid (t := specToken kw) hs.symm).1.1.bounds
      simp only [specScan, yield_expression.preceding_line_break_eq, Std.bind_ok,
        show (specToken kw).kind = specTokenKind kw.kind by rfl]
      cases (specToken kw).precedingLineBreak with
      | true =>
        simp only [↓reduceIte]
        exact keep_check ext rel ht
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, kind_ne, Std.bind_ok,
          show specTokenKind .KwExtends = .kwExtends by rfl]
        by_cases key : specTokenKind kw.kind = .kwExtends
        case neg =>
          simp only [ite_eq_right key, ↓reduceIte]
          exact keep_check ext rel ht
        have invalid := type_word.invalid_escape_eq ctx kw
        rw [← hc] at invalid
        simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte,
          invalid, Std.bind_ok]
        by_cases escaped : (!ctx.flags.typeProbe &&
            ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
        · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext, rfl⟩
        simp only [ite_eq_right escaped]
        step with trace.Trace.push_entries t.log kw ext.2.1 as ⟨r, log, hp⟩
        rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, pushed⟩
        · simp only [failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext,
            Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
        let head : Head := ⟨s.log.live, {q with pos := kw.span.stop}, check⟩
        have more := full.Extends.append_log (s := t) hv pushed
        have lo := rel.node_rel.2.2.bounds.1
        rw [rel.node_rel.2.1] at lo
        have ready : Ready src s {t with log} head ctx a first {tokens := [specToken kw]}
            head.q.pos := ⟨hm, hc, h, h32, ih, rfl, ext.trans more, rel.node_rel.grow more,
          lo.trans (rel.gap.trans bounds.1), Nat.le_refl _, bounds.2, by simp [pushed, ht]⟩
        apply WP.spec_mono (body_spec ready)
        rintro ⟨next, u⟩ done
        exact done.weaken_cursor (rel.lo.trans (rel.gap.trans bounds.1))

private theorem union_bound {src : Full.Read.Input} {pos d stop : Nat} {ctx : Initial.Context}
    {v : Full.Node} {tr : Initial.Derivation}
    (hit : Full.Read.run (Full.incremental Full.driverRules) src d .union_type ctx pos =
      .hit v stop tr) : pos ≤ src.length := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Full.run_incremental_union_type _ rfl, Full.TypeSeries.reply] at hit
    cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rw [hs] at hit; cases hit
    | ok x =>
      have limits := (reader.scan_valid hs).1.1.bounds
      exact limits.1.trans limits.2

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    (do let next ← start s q; ok (next, s)) ⦃ next t => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .conditional_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_conditional_type _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .UnionType) ctx rfl hm hc h)
  intro r t answer
  change dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .union_type ctx q.pos.val) at answer
  obtain ⟨ext, reply⟩ := answer
  cases r with
  | Err err =>
    simp only [driver.resume, resume_type, after_check, Full.conditionalTypeReply, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err with
    | Pending d => exact ⟨reply.1, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨a, _, tr, hit, ok, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .union_type) rfl (union_bound hit) hit
    obtain ⟨check, unpacked, valid⟩ := cursor.unpack_spec ok progress.1.le
    let first := {tr with marks :=
      ⟨.conditional_type, "union", q.pos.val, check.stop.val⟩ :: tr.marks}
    rw [driver.resume, resume_type, Full.conditionalTypeReply_hit hit, valid.end_eq]
    exact after_check_spec src s t q ctx check a first
      (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext value unpacked
      ⟨rfl, valid.node_rel, valid.lo, valid.gap, valid.bound⟩ tokens

end seedbed_typescript.parser.driver.conditional_type
