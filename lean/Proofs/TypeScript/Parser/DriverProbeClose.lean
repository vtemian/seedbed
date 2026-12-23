import Proofs.TypeScript.Parser.DriverCommaClose
import Spec.TypeScript.Full.ProbeParameterTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

theorem close_spec (src : Slice U8) (t : full.Parser) (head : Head) (ctx : Initial.Context)
    {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode) (h : t.log.Valid)
    (lo : head.start.val ≤ head.items.span.start.val)
    (rel : full.ItemsRel (specSource src) t head.items v head.items.span.stop.val) :
    close src t head ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r out
        (Full.probeParameterFinish (specSource src) ctx head.start.val v) ⦄ := by
  have stop : v.span.stop = head.items.span.stop.val := congrArg Span.stop rel.span
  unfold close Full.probeParameterFinish
  apply WP.spec_bind (scanner.scan_correct src head.items.span.stop .TypeDelimiter t.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [stop, ← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, .refl h, rfl⟩
  | Ok right =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .RightParen = .rightParen by rfl]
    by_cases hr : specTokenKind right.kind = .rightParen
    · simp only [ite_eq_left hr]
      exact comma.close_spec src t head ctx hm h lo rel
    simp only [ite_eq_right hr, WP.spec_ok]
    refine ⟨_, rfl, .refl h, _, _, _, rfl,
      ⟨_, _, rfl, ⟨rfl, rfl, lo, Nat.le_refl _, rel.bounds.2, rel⟩⟩, ?_⟩
    simp

end seedbed_typescript.parser.driver.parameter_probe
