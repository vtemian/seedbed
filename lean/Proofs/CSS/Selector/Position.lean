import Proofs.CSS.Token
import Spec.CSS.Selector.Position
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.position

open Spec.CSS.Selector

def specPosition : CssPosition → Position
  | .Start => .start
  | .Relative => .relative
  | .Gap => .gap
  | .TypeName => .typeName
  | .Universal => .universal
  | .Compound => .compound
  | .Dot => .dot
  | .Colon => .colon
  | .DoubleColon => .doubleColon
  | .LocalName => .localName
  | .Bar => .bar
  | .NamedBar => .namedBar
  | .Column => .column
  | .Invalid => .invalid

private def specAtom : Atom → Spec.CSS.Selector.Atom
  | .Skip => .skip
  | .Space => .space
  | .Ident => .ident
  | .Star => .star
  | .Bar => .bar
  | .Dot => .dot
  | .Id => .id
  | .Brackets => .brackets
  | .Nesting => .nesting
  | .Colon => .colon
  | .Function => .function
  | .Combinator => .combinator
  | .Other => .other

private theorem delim_spec (c : U32) :
    delim c ⦃ r => specAtom r = selectorDelim c.val ⦄ := by
  unfold delim
  split <;> simp only [WP.spec_ok]
  all_goals try rfl
  simp_all [selectorDelim, specAtom, u32_eq_iff]
  split_ifs <;> first | rfl | contradiction | (rename_i h; rcases h with h | h | h <;> contradiction)

@[step]
private theorem atom_spec (src : Slice U8) (t : token.Token) :
    atom src t ⦃ r => specAtom r = Spec.CSS.Selector.atom (specSource src) (specToken t) ⦄ := by
  cases h : t.kind <;> simp [atom, Spec.CSS.Selector.atom, specToken, h, specKind, specAtom]
  step as ⟨s, hs⟩
  rw [← hs]
  exact delim_spec s.value

private theorem shift_spec (p : CssPosition) (s : Atom) :
    shift p s ⦃ r => specPosition r = (specPosition p).shift (specAtom s) ⦄ := by
  cases s <;> cases p <;>
    simp only [shift, leading, selector_complete, type_or_name, bar, require, Std.bind_ok,
      Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

@[step]
theorem selector_step_spec (src : Slice U8) (p : CssPosition) (t : token.Token) :
    selector_step src p t ⦃ r => specPosition r =
      selectorStep (specSource src) (specPosition p) (specToken t) ⦄ := by
  unfold selector_step selectorStep
  step as ⟨s, hs⟩
  rw [← hs]
  exact shift_spec p s

@[step]
theorem selector_complete_spec (p : CssPosition) :
    selector_complete p ⦃ r => r = selectorComplete (specPosition p) ⦄ := by
  cases p <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.position
