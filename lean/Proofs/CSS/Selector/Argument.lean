import Proofs.CSS.Priority
import Spec.CSS.Selector.Argument
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.argument

open Spec.CSS.Selector

def specArgument : CssArgument → Argument
  | .Direction => .direction
  | .Language => .language
  | .AfterLanguage => .afterLanguage
  | .Highlight => .highlight
  | .Done => .done
  | .Invalid => .invalid

private theorem match_eq (src : Slice U8) (p stop : Usize) (word : Slice U8) :
    spelling.name_matches src p stop word =
      ok (Spec.CSS.nameMatches (specSource src) p.val stop.val (specSource word)) := by
  have h := spelling.name_matches_spec src p stop word
  cases e : spelling.name_matches src p stop word <;> simp [e] at h
  rw [h]

private theorem or_ok (a b : Bool) :
    (if a then ok true else ok b) = ok (a || b) := by cases a <;> rfl

@[step]
private theorem reserved_name_spec (src : Slice U8) (t : token.Token) :
    reserved_name src t ⦃ r => r = reservedName (specSource src) (specToken t) ⦄ := by
  simp only [reserved_name, lift, Std.bind_ok, match_eq, or_ok, WP.spec_ok,
    reservedName, excludedNames, List.any_cons, List.any_nil, Bool.or_false]
  rfl

@[step]
theorem argument_step_spec (src : Slice U8) (a : CssArgument) (t : token.Token) :
    argument_step src a t ⦃ r => specArgument r =
      argumentStep (specSource src) (specArgument a) (specToken t) ⦄ := by
  obtain ⟨k, p, q⟩ := t
  cases k <;> simp [argument_step, priority.trivia, argumentStep, specKind, specToken]
  all_goals cases a <;> simp [specArgument]
  let t : token.Token := ⟨.Ident, p, q⟩
  change (do
    let b ← reserved_name src t
    if b then ok CssArgument.Invalid else ok CssArgument.Done) ⦃ r => specArgument r =
      if reservedName (specSource src) (specToken t) then .invalid else .done ⦄
  step as ⟨b, hb⟩
  rw [← hb]
  cases b <;> exact (WP.spec_ok _).mpr rfl

@[step]
theorem argument_complete_spec (a : CssArgument) :
    argument_complete a ⦃ r => r = argumentComplete (specArgument a) ⦄ := by
  cases a <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.argument
