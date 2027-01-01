import Proofs.PHP.Outside
import Spec.PHP.Transition
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial.parser

def specMode : Mode → Spec.PHP.Initial.Mode
  | .Top => .top
  | .Operand plus star => .operand (plus.map (·.val)) (star.map (·.val))
  | .Value plus => .value (plus.map (·.val))

def specRow : Row → Spec.PHP.Initial.Row
  | .Html i j => .html i.val j.val
  | .Empty i j => .empty i.val j.val
  | .Header i j => .header i.val j.val
  | .Number i => .number i.val
  | .Times op rhs => .times op.val rhs.val
  | .Add op => .add op.val
  | .Echo i j => .echo i.val j.val

def specEmit : Emit → List Spec.PHP.Initial.Row
  | .Zero => []
  | .One r => [specRow r]
  | .Two a b => [specRow a, specRow b]

def specExpected : Expected → Spec.PHP.Initial.Expected
  | .Statement => .statement
  | .Integer => .integer
  | .OperatorOrEnd => .operatorOrEnd

def specTransition : core.result.Result (Mode × Emit) Expected →
    Except Spec.PHP.Initial.Expected (Spec.PHP.Initial.Mode × List Spec.PHP.Initial.Row)
  | .Ok (m, out) => .ok (specMode m, specEmit out)
  | .Err e => .error (specExpected e)

@[step]
theorem single_spec (start stop : Usize) :
    single start stop ⦃ r => r = decide (stop.val = start.val + 1) ⦄ := by
  unfold single
  split
  · step as ⟨len, hl⟩
    have eq : len = 1#usize ↔ len.val = 1 :=
      ⟨fun h => h ▸ rfl, fun _ => by scalar_tac⟩
    simp [eq]
    scalar_tac
  · simp
    scalar_tac

@[step]
theorem after_value_spec (plus : Option Usize) (start : Usize) (t : Token) :
    after_value plus start t ⦃ r => specTransition r =
      Spec.PHP.Initial.transition (.value (plus.map (·.val))) (specToken start.val t) ⦄ := by
  obtain ⟨k, stop⟩ := t
  cases k
  case Semicolon => cases plus <;> simp only [after_value, WP.spec_ok] <;> rfl
  all_goals simp only [after_value, WP.spec_ok]
  all_goals try rfl
  all_goals
    step as ⟨b, hb⟩
    rw [hb]
    cases plus <;> by_cases he : stop.val = start.val + 1 <;>
      simp [specTransition, specToken, specKind, specExpected, specMode, specEmit, specRow,
        Spec.PHP.Initial.transition, Spec.PHP.Initial.addition, he]

@[step]
theorem transition_spec (m : Mode) (start : Usize) (t : Token) :
    transition m start t ⦃ r => specTransition r =
      Spec.PHP.Initial.transition (specMode m) (specToken start.val t) ⦄ := by
  cases m with
  | Top =>
    obtain ⟨k, stop⟩ := t
    cases k <;> simp only [transition, WP.spec_ok] <;> rfl
  | Value plus => exact after_value_spec plus start t
  | Operand plus star =>
    obtain ⟨k, stop⟩ := t
    cases k <;> simp only [transition, Std.bind_ok, Bool.false_eq_true, ite_false, ite_true, WP.spec_ok]
    all_goals try rfl
    step as ⟨b, hb⟩
    rw [hb]
    cases star <;> by_cases he : stop.val = start.val + 1 <;>
      simp [specTransition, specToken, specKind, specExpected, specMode, specEmit, specRow,
        Spec.PHP.Initial.transition, Spec.PHP.Initial.numberRow, he]

end seedbed_php.initial.parser
