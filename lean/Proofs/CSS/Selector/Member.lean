import Proofs.CSS.Selector.Read
import Proofs.CSS.Selector.TypeCheck
import Spec.CSS.Selector.Member
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.member

open Spec.CSS.Selector check position

def specMember (m : CssSelectorMember) : Member :=
  ⟨specSelectorCursor m.cursor, read.specContext m.context⟩

def specStep (s : CssSelectorMember × Option pseudos.CssPseudo) : Member × Option Pseudo :=
  (specMember s.1, s.2.map specPseudo)

private theorem after_colon_eq (p : CssPosition) :
    after_colon p = ok (afterColon (specPosition p)) := by
  cases p <;> rfl

@[step]
private theorem ampersand_spec (src : Slice U8) (t : token.Token) :
    ampersand src t ⦃ r => r = Spec.CSS.Selector.ampersand (specSource src) (specToken t) ⦄ := by
  cases h : t.kind <;> simp [ampersand, Spec.CSS.Selector.ampersand, specToken, h, specKind]
  step as ⟨s, hs⟩
  simp [← hs, specScalar, u32_eq_iff]
  exact Bool.eq_iff_iff.mpr (by simp)

@[step]
private theorem member_allows_spec (src : Slice U8) (m : CssSelectorMember) (t : token.Token)
    (nesting : Bool) :
    member_allows src m t nesting ⦃ r =>
      r = memberAllows (specSource src) (specMember m) (specToken t) nesting ⦄ := by
  cases h : m.context.subject <;>
    simp [member_allows, memberAllows, specMember, read.specContext, h, subject.specSubject,
      specToken, specSelectorCursor, after_colon_eq, position_ne, show specPosition .Gap = .gap from rfl]
  case Real =>
    cases nesting
    · simp
      step as ⟨b, hb⟩
      simp [hb, specToken]
    · simp
  all_goals
    step as ⟨b, hb⟩
    rw [← hb]
    cases b <;> simp
    split
    · simp_all
    split
    · simp_all
    · step as ⟨x, hx⟩
      simp_all [bne, show specKind .Colon = .colon from rfl]

@[step]
theorem advance_member_spec (src : Slice U8) (names : Slice (alloc.vec.Vec U32))
    (m : CssSelectorMember) (t : token.Token) (nesting : Bool) :
    advance_member src names m t nesting ⦃ r => specResult specStep r =
      advanceMember (specSource src) (names.val.map namespace.specName)
        (specMember m) (specToken t) nesting ⦄ := by
  unfold advance_member advanceMember
  step as ⟨out, hout⟩
  rw [show (specMember m).cursor = specSelectorCursor m.cursor from rfl, ← hout]
  cases out with
  | Err d => exact (WP.spec_ok _).mpr rfl
  | Ok c =>
    simp only [specResult]
    step as ⟨b, hb⟩
    rw [← hb]
    cases b
    · exact (WP.spec_ok _).mpr rfl
    simp only [↓reduceIte, after_colon_eq, Std.bind_ok, position_eq, specSelectorCursor,
      show specPosition .Compound = .compound from rfl,
      show specPosition .DoubleColon = .doubleColon from rfl]
    split
    case isFalse h =>
      simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
    rename_i h
    simp only [h, Bool.true_and]
    split
    case isFalse => exact (WP.spec_ok _).mpr rfl
    step as ⟨p, hp⟩
    rw [show (specMember m).context = read.specContext m.context from rfl, ← hp]
    cases p <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.member
