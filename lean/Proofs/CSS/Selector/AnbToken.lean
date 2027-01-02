import Proofs.CSS.Number
import Proofs.CSS.Selector.NTerm
import Spec.CSS.Selector.AnbToken
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.anb_token

open Spec.CSS.Selector

def specAnbToken : CssAnbToken → AnbToken
  | .Skip => .skip
  | .Space => .space
  | .Plus => .plus
  | .Minus => .minus
  | .Unsigned => .unsigned
  | .Signed => .signed
  | .Parity => .parity
  | .Filter => .filter
  | .Bare n => .bare (n_term.specNTerm n)
  | .Scaled n => .scaled (n_term.specNTerm n)
  | .Other => .other

private theorem term_spec (src : Slice U8) (p stop : Usize) (bare : Bool) :
    term src p stop bare ⦃ r => specAnbToken r = anbTerm (specSource src) p.val stop.val bare ⦄ := by
  unfold term anbTerm
  step as ⟨o, ho⟩
  rw [← ho]
  cases o <;> cases bare <;> exact (WP.spec_ok _).mpr rfl

private theorem name_spec (src : Slice U8) (p stop : Usize) :
    «name» src p stop ⦃ r => specAnbToken r = anbName (specSource src) p.val stop.val ⦄ := by
  simp only [«name», lift, Std.bind_ok, anbName]
  step as ⟨x, hx⟩
  change x = Spec.CSS.nameMatches (specSource src) p.val stop.val (codes "odd") at hx
  rw [← hx]
  cases x
  case true => exact (WP.spec_ok _).mpr rfl
  simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
  step as ⟨y, hy⟩
  change y = Spec.CSS.nameMatches (specSource src) p.val stop.val (codes "even") at hy
  rw [← hy]
  split
  · exact (WP.spec_ok _).mpr rfl
  step as ⟨z, hz⟩
  change z = Spec.CSS.nameMatches (specSource src) p.val stop.val (codes "of") at hz
  rw [← hz]
  split
  · exact (WP.spec_ok _).mpr rfl
  step as ⟨o, ho⟩
  change o.map (·.val) = Spec.CSS.namePrefixEnd (specSource src) p.val stop.val [45] at ho
  rw [← ho]
  cases o with
  | none => exact term_spec src p stop true
  | some i => exact term_spec src i stop false

private theorem number_spec (src : Slice U8) (p stop : Usize) (dim : Bool) :
    number src p stop dim ⦃ r => specAnbToken r = anbNumber (specSource src) p.val stop.val dim ⦄ := by
  unfold number anbNumber
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [run.specRun] at hj
  simp only [← hi, ← hj]
  split
  · simp [show ¬ i.val < j.val by scalar_tac, specAnbToken]
  rw [ite_eq_left (show i.val < j.val by scalar_tac)]
  cases dim
  case true => exact term_spec src j stop false
  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
  split
  · simp [show j.val ≠ stop.val by scalar_tac, specAnbToken]
  rw [ite_eq_left (show j.val = stop.val by scalar_tac)]
  split
  · subst i
    simp [specAnbToken]
  · simp [show i.val ≠ p.val by scalar_tac, specAnbToken]

@[step]
theorem anb_token_spec (src : Slice U8) (t : token.Token) :
    anb_token src t ⦃ r => specAnbToken r = anbToken (specSource src) (specToken t) ⦄ := by
  cases h : t.kind <;> simp [anb_token, anbToken, specKind, specToken, h, specAnbToken]
  · exact name_spec src t.start t.stop
  · step as ⟨s, hs⟩
    rw [← hs]
    clear hs
    split
    · rename_i hplus
      rw [show (specScalar s).value = 43 by change s.value.val = 43; rw [hplus]; rfl]
      exact (WP.spec_ok _).mpr rfl
    · rename_i hminus
      rw [show (specScalar s).value = 45 by change s.value.val = 45; rw [hminus]; rfl]
      exact (WP.spec_ok _).mpr rfl
    · rename_i hplus hminus
      have a : (specScalar s).value ≠ 43 := fun e => hplus (UScalar.eq_of_val_eq e)
      have b : (specScalar s).value ≠ 45 := fun e => hminus (UScalar.eq_of_val_eq e)
      rw [ite_eq_right a, ite_eq_right b]
      exact (WP.spec_ok _).mpr rfl
  · exact number_spec src t.start t.stop false
  · exact number_spec src t.start t.stop true

end seedbed_css.selectors.anb_token
