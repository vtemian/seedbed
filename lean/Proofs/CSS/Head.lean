import Proofs.CSS.Priority
import Spec.CSS.Head
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem hyphenEnd_hit {src : Source} {i j : Nat} :
    hyphenEnd src i = some j ↔ runPoint src i .name = some ⟨45, j⟩ := by
  unfold hyphenEnd
  cases runPoint src i .name with
  | none => simp
  | some s =>
    obtain ⟨v, next⟩ := s
    simp only [Option.some.injEq, Scalar.mk.injEq]
    split <;> simp_all

theorem customPrefix_exact {src : Source} {t : Token} :
    customPrefix src t = true ↔ ∃ i j, runPoint src t.start .name = some ⟨45, i⟩ ∧
      runPoint src i .name = some ⟨45, j⟩ ∧ j ≤ t.stop := by
  simp only [← hyphenEnd_hit, customPrefix]
  cases hyphenEnd src t.start with
  | none => simp
  | some i => simp; cases hyphenEnd src i <;> simp

theorem kindAt_live {ts : List Token} {i : Nat} {k : Kind} (h : kindAt ts i k) :
    i < ts.length := by
  apply Nat.lt_of_not_ge
  intro he
  simp [kindAt, List.getElem?_eq_none he] at h

theorem declarationHead_colon {src : Source} {ts : List Token} {i j : Nat} {custom : Bool}
    (h : declarationHead src ts i = some (j, custom)) :
    i < j ∧ j < ts.length ∧ kindAt ts j .colon := by
  unfold declarationHead at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    next ok =>
      cases h
      exact ⟨Nat.le_add_right _ _, kindAt_live ok.2, ok.2⟩
    · contradiction

end Spec.CSS

namespace seedbed_css.head

@[step]
theorem hyphen_end_spec (src : Slice U8) (p : Usize) :
    hyphen_end src p ⦃ r => r.map (·.val) = Spec.CSS.hyphenEnd (specSource src) p.val ⦄ := by
  unfold hyphen_end Spec.CSS.hyphenEnd
  step as ⟨o, ho⟩
  simp only [run.specRun] at ho
  rw [← ho]
  cases o <;> simp [specScalar, u32_eq_iff]
  split <;> simp_all

@[step]
theorem custom_prefix_spec (src : Slice U8) (t : token.Token) :
    custom_prefix src t ⦃ b => b = Spec.CSS.customPrefix (specSource src) (specToken t) ⦄ := by
  unfold custom_prefix Spec.CSS.customPrefix
  step as ⟨o, ho⟩
  rw [show (specToken t).start = t.start.val by rfl, ← ho]
  cases o with
  | none => simp
  | some p =>
    step as ⟨q, hq⟩
    cases q <;> simp [← hq]
    rfl

private theorem kind_index (a : token.CssKind) :
    a.read_discriminant.val = (specKind a).ctorIdx := by
  cases a <;> simp [token.CssKind.read_discriminant, specKind] <;> rfl

@[step]
theorem kind_eq_spec (a b : token.CssKind) :
    token.CssKind.Insts.CoreCmpPartialEqCssKind.eq a b ⦃ r => r = (specKind a == specKind b) ⦄ := by
  unfold token.CssKind.Insts.CoreCmpPartialEqCssKind.eq
  rw [WP.spec_ok]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, beq_iff_eq, IScalar.eq_equiv, kind_index, kind_index, Int.ofNat_inj]
  have inv : Function.LeftInverse Spec.CSS.Kind.ofNat Spec.CSS.Kind.ctorIdx :=
    Spec.CSS.Kind.ofNat_ctorIdx
  exact inv.injective.eq_iff

@[step]
theorem kind_at_spec (ts : Slice token.Token) (i : Usize) (k : token.CssKind) :
    kind_at ts i k ⦃ b => b = Spec.CSS.kindAt (ts.val.map specToken) i.val (specKind k) ⦄ := by
  unfold kind_at Spec.CSS.kindAt
  dsimp only
  split
  · step as ⟨t, ht⟩
    rw [token_hit ts i t (by scalar_tac) ht]
    exact kind_eq_spec t.kind k
  · rw [List.getElem?_eq_none (by simp; scalar_tac)]
    simp

@[step]
theorem declaration_head_spec (src : Slice U8) (ts : Slice token.Token) (i : Usize) :
    declaration_head src ts i ⦃ r => r.map (fun p => (p.1.val, p.2)) =
      Spec.CSS.declarationHead (specSource src) (ts.val.map specToken) i.val ⦄ := by
  unfold declaration_head Spec.CSS.declarationHead
  dsimp only
  split
  · rw [List.getElem?_eq_none (by simp; scalar_tac)]
    simp
  · step as ⟨t, ht⟩
    rw [token_hit ts i t (by scalar_tac) ht]
    cases h : t.kind <;> simp [specToken, h, specKind]
    step as ⟨j, hj⟩
    step as ⟨colon, hc⟩
    step as ⟨b, hb⟩
    simp only [specKind] at hb
    simp only [← hj, ← hc, ← hb]
    split
    · step as ⟨x, hx⟩
      simp [hx, specToken, specKind]
    · simp

end seedbed_css.head
