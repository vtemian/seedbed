import Proofs.CSS.Selector.Pseudo
import Spec.CSS.Selector.Subject
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.subject

open Spec.CSS pseudos

def specSubject : CssSubject → Selector.Subject
  | .Real => .real
  | .Generated => .generated
  | .Letter => .letter
  | .Search => .search
  | .Backed => .backed
  | .Leaf => .leaf

@[step]
private theorem form_spec (role : CssPseudo) (double functional realOnly : Bool) :
    form role double functional realOnly ⦃ r => r =
      Selector.pseudoForm (specPseudo role) double functional realOnly ⦄ := by
  cases role <;> cases double <;> cases functional <;> cases realOnly <;>
    simp only [form, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

private theorem follow_spec (s : CssSubject) (role : CssPseudo) :
    follow s role ⦃ r => r.map specSubject = Selector.follow (specSubject s) (specPseudo role) ⦄ := by
  cases s <;> cases role <;>
    simp only [follow, on_element, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

@[step]
theorem pseudo_step_spec (s : CssSubject) (role : CssPseudo) (double functional realOnly : Bool) :
    pseudo_step s role double functional realOnly ⦃ r => r.map specSubject =
      Selector.pseudoStep (specSubject s) (specPseudo role) double functional realOnly ⦄ := by
  unfold pseudo_step Selector.pseudoStep
  step as ⟨b, hb⟩
  rw [← hb]
  split
  · exact follow_spec s role
  · exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.subject
