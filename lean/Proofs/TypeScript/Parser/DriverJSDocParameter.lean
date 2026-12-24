import Proofs.TypeScript.Parser.DriverTypeAhead
import Proofs.TypeScript.Parser.DriverFailure
import Spec.TypeScript.Full.JSDocParameterRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc

open Spec.TypeScript

private theorem named_eq (k : token.TokenKind) :
    named k = ok (decide (specTokenKind k = .kwThis ∨ specTokenKind k = .kwNew)) := by
  simp only [named, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .KwThis = .kwThis by rfl, show specTokenKind .KwNew = .kwNew by rfl]
  by_cases first : specTokenKind k = .kwThis <;> simp [first]

private theorem starts_spec (src : reader.Input) (mode : token.Mode) (ctx : Initial.Context)
    (first : token.Token) (hm : ctx.mode = specMode mode)
    (hp : first.span.stop.val ≤ src.spec.bytes.length) :
    starts src mode (full.project ctx) first ⦃ r =>
      r = Full.jsdocLead src.spec ctx (specToken first) ⦄ := by
  simp only [starts, kind_eq, Std.bind_ok, decide_eq_true_eq, Full.jsdocLead,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show specTokenKind .LeftParen = .leftParen by rfl,
    show specTokenKind .RightParen = .rightParen by rfl]
  by_cases hr : specTokenKind first.kind = .rightParen
  · simp only [hr, ↓reduceIte]
    rw [WP.spec_ok]
    simp [Full.parameterOrTypeLead, Full.typeArgumentLead,
      show Initial.NameRole.ordinary.accepts .rightParen = false by decide +kernel]
  simp only [ite_eq_right hr]
  by_cases hl : specTokenKind first.kind = .leftParen
  · simp only [ite_eq_left hl]
    exact type_ahead.ahead_spec src mode ctx first hm hp
  simp [hl, type_ahead.starts_eq src mode ctx first true hm, WP.spec_ok, Full.typeLeadAt,
    Full.parenthesizedTypeLead,
    show (specToken first).kind = specTokenKind first.kind by rfl,
    show (specTokenKind first.kind == .rightParen) = false from beq_eq_false_iff_ne.mpr hr]

private theorem typed_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    Delivers src (q.depth.val + 1) (nodePost src s (.fail (Full.jsdocPending q.depth.val)))
      (.Call (.Node .JsdocParameterType) q .Forward) s := by
  apply Delivers.forward_failure (q := q) (ctx := ctx) ih hm hc h
  exact Full.jsdocPending_run (extra := Full.driverRules) rfl

theorem parameter_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    parameter src s.mode q ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .jsdoc_parameter ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_jsdoc_parameter _ rfl rfl, Full.jsdocParameterIssue]
  unfold parameter
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok first =>
    simp only [specScan, named_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken first).kind = specTokenKind first.kind by rfl,
      show (specToken first).span.stop = first.span.stop.val by rfl]
    by_cases hn : specTokenKind first.kind = .kwThis ∨ specTokenKind first.kind = .kwNew
    · simp only [ite_eq_left hn]
      apply WP.spec_bind (reader.scan_doc_spec src first.span.stop .Normal s.mode)
      intro next hi
      simp only [specGoal, ← hm] at hi
      rw [← hi]
      cases next with
      | Err =>
        simp only [failed, WP.spec_ok]
        exact Delivers.done ⟨.refl h, rfl⟩
      | Ok colon =>
        simp only [specScan, kind_ne, Std.bind_ok,
          show (specToken colon).kind = specTokenKind colon.kind by rfl,
          show specTokenKind .Colon = .colon by rfl]
        by_cases sep : specTokenKind colon.kind = .colon
        · simp only [ite_eq_left sep, Bool.false_eq_true, ↓reduceIte, typed, WP.spec_ok]
          exact typed_spec src s { q with pos := colon.span.stop } ctx hm hc h ih
        · simp only [ite_eq_right sep, ↓reduceIte, failed, WP.spec_ok]
          exact Delivers.done ⟨.refl h, rfl⟩
    simp only [ite_eq_right hn, hc]
    apply WP.spec_bind (starts_spec src s.mode ctx first hm (reader.scanned_bounds (x := first) hs.symm).2)
    intro yes hy
    rw [← hy]
    cases yes
    · simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl, rfl⟩
    · simp only [↓reduceIte, typed, WP.spec_ok]
      exact typed_spec src s q ctx hm hc h ih

end seedbed_typescript.parser.driver.jsdoc
