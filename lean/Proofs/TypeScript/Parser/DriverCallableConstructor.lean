import Proofs.TypeScript.Parser.DriverCallableTypes
import Proofs.TypeScript.Parser.DriverArrowRecord
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

theorem constructor_keyword_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (id : Option full.NodeId) (start : Usize)
    (modifier : Option Token) (kw : token.Token)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (site : Origin.Rel src.spec t ctx (.Constructor id)
      (.construct modifier (specToken kw)))
    (hs : start.val = (modifier.getD (specToken kw)).span.start)
    (lower : q.pos.val ≤ kw.span.stop.val)
    (lo : start.val ≤ kw.span.stop.val) (hi : kw.span.stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ Full.HintReport.bare (modifier.toList)) :
    constructor_keyword t ⟨q, s.log.live⟩ id start kw ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.constructorKeyword src.spec ctx q.pos.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
        modifier (specToken kw))) next u ⦄ := by
  simp only [constructor_keyword, Full.constructorKeyword, hc, type_word.invalid_escape_eq, Std.bind_ok]
  by_cases escaped : (!ctx.flags.typeProbe &&
      ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
  · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  simp only [ite_eq_right escaped]
  step with trace.Trace.push_entries t.log kw ext.2.1 as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, seen⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
  let u := { t with log }
  have grow : full.Extends s u := ext.trans (full.Extends.append_log hv seen)
  apply WP.spec_bind (constructor_types_spec src s u q ctx id start modifier kw hm hc h h32 ih
    grow site hs lower lo hi (by simp [u, seen, ht]))
  intro next done
  rw [WP.spec_ok]
  exact done

theorem construct_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    construct src s q ⦃ next t => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .constructor_type ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_constructor_type _ rfl, Full.constructorTypeReply, construct]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok first =>
    have lower : q.pos.val ≤ first.span.stop.val := (reader.scan_valid hs.symm).1.1.bounds.1
    have bounds := reader.scanned_bounds (x := first) hs.symm
    simp only [specScan, trace.Trace.checkpoint, kind_eq, kind_ne, Std.bind_ok, decide_eq_true_eq,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show specTokenKind .KwNew = .kwNew by rfl, show specTokenKind .KwAbstract = .kwAbstract by rfl]
    by_cases key : specTokenKind first.kind = .kwNew
    · simp only [ite_eq_left key]
      exact constructor_keyword_spec src s s q ctx none first.span.start none first hm hc h h32 ih
        (.refl h) rfl rfl lower bounds.1 bounds.2 (by simp)
    simp only [ite_eq_right key]
    by_cases modifier : specTokenKind first.kind = .kwAbstract
    case neg =>
      simp only [ite_eq_right modifier, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left modifier, Bool.false_eq_true, ↓reduceIte, Full.abstractConstructor,
      show (specToken first).span.stop = first.span.stop.val by rfl]
    apply WP.spec_bind (reader.scan_doc_spec src first.span.stop .Normal s.mode)
    intro next hn
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases next with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    | Ok kw =>
      have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes first.span.stop.val .normal =
          .ok (specToken kw) := hn.symm
      simp only [specScan, show (specToken kw).kind = specTokenKind kw.kind by rfl]
      by_cases newKey : specTokenKind kw.kind = .kwNew
      case neg =>
        simp only [ite_eq_right newKey, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left newKey, Bool.false_eq_true, ↓reduceIte, hc,
        type_word.invalid_escape_eq, Std.bind_ok]
      by_cases escaped : (!ctx.flags.typeProbe &&
          ((specToken first).flags.fixed || (specToken first).flags.braced)) = true
      · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      simp only [ite_eq_right escaped]
      have decode : full.decodeNode src.spec (full.decode src.spec s.nodes.val)
          ⟨first.span, full.project ctx, .Modifier .KwAbstract⟩ =
          some (Full.Node.inContext ctx (specSpan first.span) .abstractKeyword .nil) := by
        rw [full.decodeNode, ite_eq_left bounds]
        rfl
      step with arrow.record_at (x := first) h h32 decode rfl as ⟨r, t, ext, result⟩
      rcases result with ⟨rfl, size⟩ | ⟨p, rfl, rel, tokens⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, size⟩
      have advance := reader.scan_progress scan (by
        change specTokenKind kw.kind ≠ .eof
        rw [newKey]
        decide)
      have site : Origin.Rel src.spec t ctx (.Constructor (some p.id))
          (.construct (some (specToken first)) (specToken kw)) :=
        Option.map_eq_some_iff.mpr ⟨_, rel.2.2, rfl⟩
      exact constructor_keyword_spec src s t q ctx (some p.id) first.span.start
        (some (specToken first)) kw (hm.trans (congrArg specMode ext.1.symm)) hc h h32 ih ext
        site rfl (lower.trans advance.1.le) (bounds.1.trans advance.1.le) advance.2 tokens

end seedbed_typescript.parser.driver.callable
