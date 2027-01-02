import Proofs.CSS.Head
import Proofs.CSS.Selector.AttributeCheck
import Proofs.CSS.Selector.Subject
import Spec.CSS.Selector.Read
open Aeneas Aeneas.Std Result

namespace seedbed_css.selectors.read

open Spec.CSS.Selector pseudos subject check

def specContext (c : CssPseudoContext) : PseudoContext :=
  ⟨specSubject c.subject, c.real_only, c.inside_has⟩

def specUse (p : CssPseudo × CssSubject) : Pseudo × Subject :=
  (specPseudo p.1, specSubject p.2)

@[step]
private theorem token_role_spec (src : Slice U8) (t : token.Token) (double : Bool) :
    token_role src t double ⦃ r => r.map specPseudo = tokenRole (specSource src) (specToken t) double ⦄ := by
  unfold token_role tokenRole
  step as ⟨i, hi⟩
  simp only [hi, beq_iff_eq, specToken, show specKind .Ident = .ident from rfl]
  split
  next ident =>
    simp only [ident, ↓reduceIte]
    cases double
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      exact pseudo_role_spec src t.start t.stop
    · simp only [↓reduceIte, Bool.true_and, lift, Std.bind_ok]
      step as ⟨o, ho⟩
      change o.map (·.val) = Spec.CSS.namePrefixEnd (specSource src) t.start.val t.stop.val
        (codes "-webkit-") at ho
      rw [← ho]
      cases o with
      | none => exact pseudo_role_spec src t.start t.stop
      | some v => exact (WP.spec_ok _).mpr rfl
  next otherKind =>
    simp only [otherKind, ↓reduceIte]
    step as ⟨f, hf⟩
    simp only [hf, beq_iff_eq, show specKind .Function = .function from rfl]
    split
    next fn =>
      simp only [fn, true_and]
      split
      · rw [ite_eq_left (show t.start.val < t.stop.val by scalar_tac)]
        step as ⟨p, hp⟩
        rw [← hp]
        exact pseudo_role_spec src t.start p
      · simp [show ¬ t.start.val < t.stop.val by scalar_tac]
    next other =>
      simp [other]

private theorem pseudo_index (a : CssPseudo) :
    a.read_discriminant.val = (specPseudo a).ctorIdx := by
  cases a <;> simp [CssPseudo.read_discriminant, specPseudo] <;> rfl

theorem pseudo_eq (a b : CssPseudo) :
    CssPseudo.Insts.CoreCmpPartialEqCssPseudo.eq a b = ok (specPseudo a == specPseudo b) := by
  unfold CssPseudo.Insts.CoreCmpPartialEqCssPseudo.eq
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, beq_iff_eq, IScalar.eq_equiv, pseudo_index, pseudo_index, Int.ofNat_inj]
  have inv : Function.LeftInverse Pseudo.ofNat Pseudo.ctorIdx := Pseudo.ofNat_ctorIdx
  exact inv.injective.eq_iff

@[step]
theorem read_pseudo_spec (src : Slice U8) (t : token.Token) (double : Bool) (c : CssPseudoContext) :
    read_pseudo src t double c ⦃ r => specResult specUse r =
      readPseudo (specSource src) (specToken t) double (specContext c) ⦄ := by
  unfold read_pseudo readPseudo
  step as ⟨role, hr⟩
  rw [← hr]
  cases role with
  | none => exact (WP.spec_ok _).mpr rfl
  | some p =>
    simp only [Option.map_some, specContext, pseudo_eq, Std.bind_ok, beq_iff_eq,
      show specPseudo .Relational = .relational from rfl]
    by_cases inside : c.inside_has = true
    case' pos =>
      simp only [inside, true_and, ↓reduceIte]
      split
      · exact (WP.spec_ok _).mpr rfl
    case' neg =>
      simp only [inside, Bool.false_eq_true, false_and, ↓reduceIte]
    all_goals
      step as ⟨f, hf⟩
      step as ⟨s, hs⟩
      change f = ((specToken t).kind == Spec.CSS.Kind.function) at hf
      rw [← hf, ← hs]
      cases s <;> exact (WP.spec_ok _).mpr rfl

end seedbed_css.selectors.read
