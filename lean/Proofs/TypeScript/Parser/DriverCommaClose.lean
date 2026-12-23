import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.ArgumentsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

def Enclosure.form : Enclosure → Full.CommaForm
  | .Arguments => .arguments
  | .Parameters => .parameters
  | .TypeParameters => .typeParameters

private def closeGoal : Enclosure → token.Goal
  | .Arguments | .Parameters => .Normal
  | .TypeParameters => .TypeDelimiter

private def closeToken : Enclosure → token.TokenKind
  | .Arguments | .Parameters => .RightParen
  | .TypeParameters => .Greater

private theorem closing_eq (f : Enclosure) : closing f = ok (closeGoal f, closeToken f) := by
  cases f <;> rfl

private theorem closeGoal_eq (f : Enclosure) : specGoal (closeGoal f) = f.form.closeGoal := by
  cases f <;> rfl

private theorem closeToken_eq (f : Enclosure) : specTokenKind (closeToken f) = f.form.closing := by
  cases f <;> rfl

theorem close_enclosed_spec (src : Slice U8) (t : full.Parser) (head : Head) (ctx : Initial.Context)
    (f : Enclosure) {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode) (h : t.log.Valid)
    (lo : head.start.val ≤ head.items.span.start.val)
    (rel : full.ItemsRel (specSource src) t head.items v head.items.span.stop.val) :
    close_enclosed src t head f ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r out
        (Full.enclosedFinish f.form (specSource src) ctx head.start.val v) ⦄ := by
  have stop : v.span.stop = head.items.span.stop.val := congrArg Span.stop rel.span
  simp only [close_enclosed, closing_eq, Std.bind_ok, Full.enclosedFinish]
  apply WP.spec_bind (scanner.scan_correct src head.items.span.stop (closeGoal f) t.mode)
  intro item hi
  rw [closeGoal_eq] at hi
  rw [hm, stop, ← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, .refl h, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok, closeToken_eq,
      show (specToken right).kind = specTokenKind right.kind by rfl]
    by_cases hr : specTokenKind right.kind = f.form.closing
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte]
      cases f <;> simp only [failed, Std.bind_ok, WP.spec_ok]
      all_goals exact ⟨_, rfl, .refl h, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec t.log right h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, .refl h, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h))⟩
    have ext := full.Extends.append_log (s := t) hv ht
    have bounds := (Initial.scan_valid (t := specToken right) hi.symm).1.1.bounds
    let span : text.Span := ⟨head.start, right.span.stop⟩
    change ok (Step.Done (.Ok (.Delimited span head.items)), { t with log }) ⦃ next out => _ ⦄
    rw [WP.spec_ok]
    refine ⟨_, rfl, ext, _, _, _, rfl,
      ⟨_, _, rfl, ⟨rfl, rfl, lo, bounds.1, bounds.2, rel⟩⟩, ?_⟩
    simp [ht]

theorem close_spec (src : Slice U8) (t : full.Parser) (head : Head) (ctx : Initial.Context)
    {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode) (h : t.log.Valid)
    (lo : head.start.val ≤ head.items.span.start.val)
    (rel : full.ItemsRel (specSource src) t head.items v head.items.span.stop.val) :
    close src t head ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r out
        (Full.enclosedFinish .parameters (specSource src) ctx head.start.val v) ⦄ :=
  close_enclosed_spec src t head ctx .Parameters hm h lo rel

end seedbed_typescript.parser.driver.comma
