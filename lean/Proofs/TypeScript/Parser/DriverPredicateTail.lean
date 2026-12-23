import Proofs.TypeScript.Parser.DriverPredicateTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_predicate

open Spec.TypeScript

private theorem follows_eq (assertion : Bool) (x : token.Token) :
    follows assertion x = ok (decide ((specToken x).kind = .kwIs ∧
      (assertion || !(specToken x).precedingLineBreak) = true)) := by
  simp only [follows, kind_eq, yield_expression.preceding_line_break_eq, Std.bind_ok,
    show (specToken x).kind = specTokenKind x.kind by rfl, show specTokenKind .KwIs = .kwIs by rfl]
  by_cases hk : specTokenKind x.kind = .kwIs <;> cases assertion <;>
    cases (specToken x).precedingLineBreak <;> simp [hk]

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {a : Full.PredicateHead}

theorem Ready.tail_spec (h : Ready src s t head ctx a) :
    tail src t head ⦃ next u => Delivers src (head.seed.q.depth.val + 1)
      (nodePost src s (Full.predicateTail (specSource src) ctx head.seed.q.pos.val
        head.subject.span.stop.val a (readType src head ctx))) next u ⦄ := by
  unfold tail Full.predicateTail
  step as ⟨item, hs⟩
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok kw =>
    have scan : Initial.scan (specSource src) head.subject.span.stop.val .normal ctx.mode =
        .ok (specToken kw) := hs.symm
    have shape : core.option.Option.is_some head.seed.modifier = a.modifier.isSome := by
      rw [← h.shape]
      cases head.seed.modifier <;> rfl
    simp only [specScan, shape, follows_eq, Std.bind_ok, decide_eq_true_eq]
    by_cases follows : (specToken kw).kind = .kwIs ∧
        (a.modifier.isSome || !(specToken kw).precedingLineBreak) = true
    case neg =>
      simp only [ite_eq_right follows, decide_eq_false follows, Bool.not_false, ↓reduceIte]
      exact h.bare_spec
    have progress := Initial.scan_progress scan (by rw [follows.1]; decide)
    have invalid := type_word.invalid_escape_eq ctx kw
    rw [← h.context] at invalid
    simp only [ite_eq_left follows, decide_eq_true follows, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, invalid, Std.bind_ok]
    by_cases escaped : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
    · simp only [ite_eq_left escaped, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    simp only [ite_eq_right escaped]
    step with trace.Trace.trace_push_spec t.log kw h.ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, added⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨h.ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h.ext.2.1))⟩
    have ready : Target src s t {t with log} head ctx a kw :=
      ⟨h, full.Extends.append_log hv added, added, progress.1.le, progress.2⟩
    exact ready.target_spec

end seedbed_typescript.parser.driver.type_predicate
