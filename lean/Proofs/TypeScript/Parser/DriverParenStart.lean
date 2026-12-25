import Proofs.TypeScript.Parser.DriverParenTypes
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.DelimitedArrowIssue
import Spec.TypeScript.Full.ModifierListEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.paren_arrow

open Spec.TypeScript

private theorem async_span {src : Full.Read.Input} {ctx : Initial.Context} {pos d stop : Nat} {kw left : Token}
    {v : Full.Node} {tr : Initial.Derivation}
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw) (hk : kw.kind = .kwAsync)
    (hn : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal = .ok left)
    (line : left.precedingLineBreak = false)
    (hit : Full.Read.run Full.grammar src d .async_arrow_head ctx pos = .hit v stop tr) :
    v.span = kw.span := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [Full.Read.run_async_arrow_head, Full.Read.asyncArrowHeadReply, hs] at hit
    by_cases bad : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp only [ite_eq_left hk, ite_eq_left bad] at hit
      contradiction
    simp only [ite_eq_left hk, ite_eq_right bad, hn, line, Bool.false_eq_true, ↓reduceIte] at hit
    cases hit
    rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (isAsync generic definite : Bool) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (hit : Full.arrowDecisionReply src.spec ctx q.pos.val isAsync generic =
      .hit (if definite then .definite else .possible) q.pos.val {}) :
    start src s q isAsync (generic, definite) ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.parenArrowSelected src.spec ctx q.pos.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
        isAsync generic definite)) next u ⦄ := by
  rw [Full.parenArrowSelected_eq]
  cases isAsync with
  | false =>
    change Full.arrowProbeReply src.spec ctx q.pos.val generic
      (Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal) = _ at hit
    obtain ⟨left, hs, kind⟩ := Full.arrowProbe_opener hit
    have ready : Full.arrowModifiersReply src.spec ctx q.pos.val q.depth.val false =
        .hit none q.pos.val {} := rfl
    rw [Full.parenArrowRead_ready hs ready]
    simp only [start, trace.Trace.checkpoint, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
    intro item scan
    simp only [specGoal, ← hm, hs] at scan
    cases item with
    | Err => cases scan
    | Ok x =>
      have same := ScanResult.ok.inj (show ScanResult.ok (specToken x) = .ok left from scan)
      subst left
      apply WP.spec_bind (before_types_spec src s s
        ⟨⟨q, s.log.live, false, definite⟩, x.span.start, none, none⟩ ctx (specToken x) none q.pos {} generic
        hm hc h h32 ih rfl (.refl h) rfl ⟨none, rfl, rfl⟩
        ⟨specToken x, hs, kind, Nat.le_refl _⟩ (by simp) rfl)
      intro next done
      rw [WP.spec_ok]
      exact done.weaken_cursor ((reader.scan_valid hs).1.1.leading)
  | true =>
    obtain ⟨kw, left, hs, hk, hn, line, kind⟩ := Full.asyncArrow_opener hit
    simp only [start, trace.Trace.checkpoint, Std.bind_ok, ↓reduceIte]
    apply WP.spec_bind (type_word.read_async_arrow_head_spec src s q ctx hm hc h h32)
    rintro ⟨r, t⟩ ⟨ext, reply⟩
    cases r with
    | Err e =>
      cases e
      case TooLarge => exact reject_large ext reply
      all_goals simp only [Full.parenArrowRead, hs, Full.arrowModifiersReply, ↓reduceIte]
      case Miss =>
        rw [reply.2]
        simp only [Initial.bindReply]
        exact reject_spec (ctx := ctx) (lead := ⟨q, s.log.live, true, definite⟩)
          (e := .Parse .Miss) (why := .miss) h ext rfl rfl
      all_goals
        rw [reply]
        simp only [Initial.bindReply]
      case Lexical e =>
        exact reject_spec (ctx := ctx) (lead := ⟨q, s.log.live, true, definite⟩)
          (e := .Parse (.Lexical e)) (why := .lexical (specLexError e)) h ext rfl rfl
      case SyntaxError p =>
        exact reject_spec (ctx := ctx) (lead := ⟨q, s.log.live, true, definite⟩)
          (e := .Parse (.SyntaxError p)) (why := .syntaxError p.val) h ext rfl rfl
      case Exhausted =>
        exact reject_spec (ctx := ctx) (lead := ⟨q, s.log.live, true, definite⟩)
          (e := .Parse .Exhausted) (why := .exhausted) h ext rfl rfl
    | Ok p =>
      obtain ⟨v, _, tr, parsed, ⟨rfl, span, means⟩, tokens⟩ := reply
      have eq := async_span hs hk hn line parsed
      have lo := means.bounds.1
      rw [eq] at lo
      have aligned := span.symm.trans eq
      have first : p.span.start.val = kw.span.start := congrArg Span.start aligned
      have stop : p.span.stop.val = kw.span.stop := congrArg Span.stop aligned
      have seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes p.span.stop.val .normal = .ok left := by
        rw [stop]
        exact hn
      have after := (reader.scan_valid hn).1.1.leading
      have ready : Full.arrowModifiersReply src.spec ctx q.pos.val q.depth.val true =
          .hit (some (Full.arrowSingleton q.pos.val v)) p.span.stop.val tr := by
        simp [Full.arrowModifiersReply, parsed, Initial.bindReply, Initial.Derivation.append]
      rw [Full.parenArrowRead_ready hs ready]
      have resolves : full.resolveOptional (full.decode src.spec t.nodes.val) (some p.id) =
          some (some v) := Option.map_eq_some_iff.mpr ⟨v, means, rfl⟩
      apply WP.spec_bind (before_types_spec src s t
        ⟨⟨q, s.log.live, true, definite⟩, p.span.start, some p.id, none⟩ ctx kw
        (some (Full.arrowSingleton q.pos.val v)) p.span.stop tr generic
        (by rw [ext.1, hm]) hc h h32 ih rfl ext first ⟨some v, resolves, rfl⟩
        ⟨left, seen, kind, lo.trans after⟩ tokens rfl)
      intro next done
      rw [WP.spec_ok]
      exact done.weaken_cursor ((reader.scan_valid hs).1.1.leading)

end seedbed_typescript.parser.driver.paren_arrow
