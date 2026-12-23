import Proofs.TypeScript.Parser.DriverCallableModifiers
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

theorem look_spec (src : Slice U8) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (hm : ctx.mode = specMode t.mode) (hc : lead.q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src lead.q.depth.val)
    (saved : lead.saved = s.log.live) (ext : full.Extends s t) (ht : t.log.tokens = s.log.tokens) :
    let call := Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val
    look src t lead ⦃ next u => Delivers src (lead.q.depth.val + 1) (cursorPost src lead.q.pos.val s
      (Full.functionAfterLook (specSource src) ctx lead.q.pos.val call
        (Full.functionTypeIssue (specSource src) ctx lead.q.pos.val call))) next u ⦄ := by
  intro call
  rw [look, Full.functionTypeIssue]
  apply WP.spec_bind (scanner.scan_correct src lead.q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, ht, rfl⟩
  | Ok left =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl]
    by_cases opening : specTokenKind left.kind = .leftParen
    case neg =>
      simp only [ite_eq_right opening, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, ht, rfl⟩
    have ready : Looking src s t lead ctx :=
      ⟨hm, hc, h, h32, ih, saved, ext, specToken left, hs.symm, opening⟩
    simp only [ite_eq_left opening, Bool.false_eq_true, ↓reduceIte, Full.functionFirstIssue]
    apply WP.spec_bind (scanner.scan_correct src left.span.stop .Normal t.mode)
    intro item hn
    simp only [specGoal, ← hm] at hn
    rw [← hn]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, ht, rfl⟩
    | Ok x =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
        show (specToken x).kind = specTokenKind x.kind by rfl,
        show specTokenKind .RightParen = .rightParen by rfl,
        show specTokenKind .Ellipsis = .ellipsis by rfl]
      by_cases endList : specTokenKind x.kind = .rightParen
      · simp only [endList, true_or, ↓reduceIte]
        exact ready.selected_spec true
      simp only [endList, false_or, ↓reduceIte]
      by_cases rest : specTokenKind x.kind = .ellipsis
      · simp only [ite_eq_left rest]
        exact ready.selected_spec true
      simp only [ite_eq_right rest, WP.spec_ok]
      exact ready.modifiers_spec left.span.stop

end seedbed_typescript.parser.driver.callable
