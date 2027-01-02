import Proofs.CSS.Selector.AttributeCheck
import Proofs.CSS.Selector.Position
import Spec.CSS.Selector.TypeCheck
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors

open Spec.CSS.Selector

private theorem position_index (p : position.CssPosition) :
    p.read_discriminant.val = (position.specPosition p).ctorIdx := by
  cases p <;> simp [position.CssPosition.read_discriminant, position.specPosition] <;> rfl

theorem position_eq (a b : position.CssPosition) :
    position.CssPosition.Insts.CoreCmpPartialEqCssPosition.eq a b =
      ok (position.specPosition a == position.specPosition b) := by
  unfold position.CssPosition.Insts.CoreCmpPartialEqCssPosition.eq
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, beq_iff_eq, IScalar.eq_equiv, position_index, position_index, Int.ofNat_inj]
  have inv : Function.LeftInverse Position.ofNat Position.ctorIdx := Position.ofNat_ctorIdx
  exact inv.injective.eq_iff

theorem position_ne (a b : position.CssPosition) :
    core.cmp.PartialEq.ne.trait_default position.CssPosition.Insts.CoreCmpPartialEqCssPosition a b =
      ok (decide (position.specPosition a ≠ position.specPosition b)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, position_eq]
  by_cases h : position.specPosition a = position.specPosition b <;> simp [h]

namespace check

def specSelectorCursor (c : CssSelectorCursor) : SelectorCursor :=
  ⟨position.specPosition c.phase, specToken c.saved⟩

@[step]
theorem advance_selector_spec (src : Slice U8) (names : Slice (alloc.vec.Vec U32))
    (c : CssSelectorCursor) (t : token.Token) :
    advance_selector src names c t ⦃ r => specResult specSelectorCursor r =
      advanceSelector (specSource src) (names.val.map namespace.specName)
        (specSelectorCursor c) (specToken t) ⦄ := by
  unfold advance_selector advanceSelector
  step as ⟨n, hn⟩
  simp only [specSelectorCursor, ← hn]
  simp only [position_eq, position_ne, Std.bind_ok, and_ok, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_iff, show position.specPosition .Invalid = .invalid from rfl,
    show position.specPosition .NamedBar = .namedBar from rfl,
    show position.specPosition .Compound = .compound from rfl,
    show position.specPosition .TypeName = .typeName from rfl]
  split
  · exact (WP.spec_ok _).mpr rfl
  split
  next bar =>
    split
    next compound =>
      step as ⟨b, hb⟩
      simp only [bar, compound, specToken, ← hb, true_and]
      cases b <;> simp [specResult, specSelectorCursor, specDiagnostic, specIssue, specToken, compound]
    next other =>
      simp only [bar, other, false_and, and_false, ↓reduceIte]
      split <;> exact (WP.spec_ok _).mpr rfl
  next other =>
    simp only [other, false_and, ↓reduceIte]
    split <;> exact (WP.spec_ok _).mpr rfl

end check
end seedbed_css.selectors
