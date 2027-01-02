import Proofs.CSS.Selector.AnbToken
import Spec.CSS.Selector.Anb
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.anb

open Spec.CSS.Selector

def specAnb : CssAnb → Anb
  | .Start => .start
  | .Plus => .plus
  | .AfterN => .afterN
  | .Offset => .offset
  | .Done => .done
  | .Filter => .filter
  | .Invalid => .invalid

private theorem shift_spec (a : CssAnb) (t : anb_token.CssAnbToken) (allow : Bool) :
    shift a t allow ⦃ r => specAnb r =
      (specAnb a).shift (anb_token.specAnbToken t) allow ⦄ := by
  cases t
  case' Bare n => cases n
  case' Scaled n => cases n
  case' Filter => cases allow
  all_goals cases a <;>
    simp only [shift, require, after_term, anb_complete, Std.bind_ok, Bool.false_eq_true,
      decide_eq_true_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

@[step]
theorem anb_step_spec (src : Slice U8) (a : CssAnb) (t : token.Token) (allow : Bool) :
    anb_step src a t allow ⦃ r => specAnb r =
      anbStep (specSource src) (specAnb a) (specToken t) allow ⦄ := by
  unfold anb_step anbStep
  step as ⟨x, hx⟩
  rw [← hx]
  exact shift_spec a x allow

@[step]
theorem anb_complete_spec (a : CssAnb) :
    anb_complete a ⦃ r => r = anbComplete (specAnb a) ⦄ := by
  cases a <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.anb
