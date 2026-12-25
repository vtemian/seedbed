import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.DriverCursorCut
import Spec.TypeScript.Full.TypeOrPredicateRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.predicate

open Spec.TypeScript

theorem ahead_eq (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    ahead src mode q = ok (Full.namedPredicateStart src.spec ctx q.pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src q.pos .Normal mode)
  simp only [specGoal, ← hm] at hs
  rw [ahead, eq, Std.bind_ok, Full.namedPredicateStart, ← hs]
  cases item with
  | Err => rfl
  | Ok first =>
    simp only [specScan, hc, arrow_probe.name_eq, Full.arrowName, Std.bind_ok,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show (specToken first).span.stop = first.span.stop.val by rfl]
    cases Initial.NameRole.ordinary.accepts (specTokenKind first.kind)
    case false => rfl
    cases ctx.permitsReference (specTokenKind first.kind)
    case false => rfl
    obtain ⟨item, next, hn⟩ := file.result_of_spec
      (reader.scan_doc_spec src first.span.stop .Normal mode)
    simp only [specGoal, ← hm] at hn
    simp only [next, Std.bind_ok, ← hn]
    cases item with
    | Err => rfl
    | Ok keyword =>
      simp only [specScan, kind_eq, yield_expression.preceding_line_break_eq, Std.bind_ok,
        show (specToken keyword).kind = specTokenKind keyword.kind by rfl,
        show specTokenKind .KwIs = .kwIs by rfl]
      by_cases kw : specTokenKind keyword.kind = .kwIs <;>
        cases (specToken keyword).precedingLineBreak <;> simp [kw]

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    start src s q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_or_predicate ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_type_or_predicate _ rfl, start, ahead_eq src s.mode q ctx hm hc,
    Std.bind_ok]
  cases Full.namedPredicateStart src.spec ctx q.pos.val <;>
    simp only [trace.Trace.checkpoint, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  · exact Delivers.forward (ih s q (.Node .«Type») ctx rfl hm hc h)
  · refine Delivers.tagged _ _ _ ?_
    exact Delivers.cut_here h (ih s q (.Node .TypePredicate) ctx rfl hm hc h)

end seedbed_typescript.parser.driver.predicate
