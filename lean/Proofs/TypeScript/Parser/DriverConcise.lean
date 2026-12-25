import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverTypeCursor
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.ConciseRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.concise

open Spec.TypeScript

private theorem project_block (ctx : Initial.Context) :
    { full.project ctx with
        yield_context := false, allow_arrow_return := true, decorator := false
        declaration_export := none, async_modifier := false } =
      full.project (Full.conciseBlockContext ctx) := by
  cases active : ctx.flags.awaitContext <;>
    simp only [Full.conciseBlockContext, full.project, active, Bool.false_eq_true, ↓reduceIte] <;>
    rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    start src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .concise_body ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_concise_body _ rfl, Full.conciseReply]
  unfold start
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl]
    by_cases brace : specTokenKind x.kind = .leftBrace
    case neg =>
      simp only [ite_eq_right brace, ↓reduceIte, WP.spec_ok]
      exact Delivers.forward (ih.cursorNode (q := q) .AssignmentExpression rfl hm hc h)
    simp only [ite_eq_left brace, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    let child := { q with context :=
      { q.context with
        yield_context := false, allow_arrow_return := true, decorator := false
        declaration_export := none, async_modifier := false } }
    have project : child.context = full.project (Full.conciseBlockContext ctx) := by
      simp only [child, hc]
      exact project_block ctx
    exact Delivers.forward (ih.cursorNode (q := child) (ctx := Full.conciseBlockContext ctx) .Block rfl hm project h)

end seedbed_typescript.parser.driver.concise
