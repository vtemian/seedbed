import Proofs.CSS.Selector.Attribute
import Proofs.CSS.Selector.Namespace
import Spec.CSS.Selector.AttributeCheck
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors

open Spec.CSS.Selector

private theorem attr_index (a : attribute.CssAttribute) :
    a.read_discriminant.val = (attribute.specAttribute a).ctorIdx := by
  cases a <;> simp [attribute.CssAttribute.read_discriminant, attribute.specAttribute] <;> rfl

theorem attr_eq (a b : attribute.CssAttribute) :
    attribute.CssAttribute.Insts.CoreCmpPartialEqCssAttribute.eq a b =
      ok (attribute.specAttribute a == attribute.specAttribute b) := by
  unfold attribute.CssAttribute.Insts.CoreCmpPartialEqCssAttribute.eq
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, beq_iff_eq, IScalar.eq_equiv, attr_index, attr_index, Int.ofNat_inj]
  have inv : Function.LeftInverse Attribute.ofNat Attribute.ctorIdx := Attribute.ofNat_ctorIdx
  exact inv.injective.eq_iff

namespace check

def specIssue : CssSelectorIssue → Issue
  | .InvalidAttribute => .invalidAttribute
  | .UnknownNamespace => .unknownNamespace
  | .InvalidSelector => .invalidSelector
  | .InvalidPseudo => .invalidPseudo

def specDiagnostic (d : CssSelectorDiagnostic) : Diagnostic :=
  ⟨specIssue d.issue, specToken d.token⟩

def specCursor (a : CssAttributeCursor) : AttrCursor :=
  ⟨attribute.specAttribute a.phase, specToken a.saved⟩

def specResult {α β : Type} (f : α → β) :
    core.result.Result α CssSelectorDiagnostic → Except Diagnostic β
  | .Ok value => .ok (f value)
  | .Err d => .error (specDiagnostic d)

theorem and_ok (a b : Bool) : (if a then ok b else ok false) = ok (a && b) := by
  cases a <;> rfl

@[step]
theorem advance_attribute_spec (src : Slice U8) (names : Slice (alloc.vec.Vec U32))
    (a : CssAttributeCursor) (t : token.Token) :
    advance_attribute src names a t ⦃ r => specResult specCursor r =
      advanceAttribute (specSource src) (names.val.map namespace.specName) (specCursor a) (specToken t) ⦄ := by
  unfold advance_attribute advanceAttribute
  step as ⟨n, hn⟩
  simp only [specCursor, ← hn]
  simp only [attr_eq, Std.bind_ok, and_ok, Bool.and_eq_true, beq_iff_eq,
    show attribute.specAttribute .Invalid = .invalid from rfl,
    show attribute.specAttribute .After = .after from rfl,
    show attribute.specAttribute .Start = .start from rfl,
    show attribute.specAttribute .Bare = .bare from rfl,
    show attribute.specAttribute .Bar = .bar from rfl]
  split
  · exact (WP.spec_ok _).mpr rfl
  split
  next bar =>
    split
    next after =>
      step as ⟨b, hb⟩
      simp only [bar, after, specToken, ← hb, true_and]
      cases b <;> simp [specResult, specCursor, specDiagnostic, specIssue, specToken, after]
    next notAfter =>
      simp only [bar, notAfter, false_and, and_false, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
  next notBar =>
    simp only [notBar, false_and, ↓reduceIte]
    split <;> exact (WP.spec_ok _).mpr rfl

end check
end seedbed_css.selectors
