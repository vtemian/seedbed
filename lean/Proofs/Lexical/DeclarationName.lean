import Proofs.Lexical.DeclarationLoop
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Lines

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.parser

theorem low_letter (k x : Nat) (h1 : 97 ≤ k) (h2 : k ≤ 122) :
    low k x = (x == k || x == k - 32) := by
  have hA : 'A'.toNat = 65 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  unfold low lower between
  simp only [hA, hZ]
  apply Bool.eq_iff_iff.2
  by_cases h : 65 ≤ x ∧ x ≤ 90
  · simp only [h, decide_true, Bool.and_self, ↓reduceIte, beq_iff_eq, Bool.or_eq_true]
    constructor
    · intro e
      right
      scalar_tac
    · intro e
      rcases e with e | e <;> scalar_tac
  · have h' : (decide (65 ≤ x) && decide (x ≤ 90)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      scalar_tac
    simp only [h', Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Bool.or_eq_true]
    constructor
    · intro e
      left
      exact e
    · intro e
      rcases e with e | e <;> scalar_tac

theorem low_u (x : Nat) : low 117 x = (x == 117 || x == 85) := low_letter 117 x (by decide) (by decide)

theorem low_t (x : Nat) : low 116 x = (x == 116 || x == 84) := low_letter 116 x (by decide) (by decide)

theorem low_f (x : Nat) : low 102 x = (x == 102 || x == 70) := low_letter 102 x (by decide) (by decide)

theorem low_8 (x : Nat) : low 56 x = (x == 56) := by
  have hA : 'A'.toNat = 65 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  unfold low lower between
  simp only [hA, hZ]
  apply Bool.eq_iff_iff.2
  by_cases h : 65 ≤ x ∧ x ≤ 90
  · simp only [h, decide_true, Bool.and_self, ↓reduceIte, beq_iff_eq]
    constructor <;> intro e <;> scalar_tac
  · have h' : (decide (65 ≤ x) && decide (x ≤ 90)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      scalar_tac
    simp only [h', Bool.false_eq_true, ↓reduceIte]

theorem dash_eq (x : Nat) : oneOf "-_" x = (x == 45 || x == 95) := by
  simp [oneOf, is]

theorem eight_eq (x : Nat) : is '8' x = (x == 56) := by
  simp [is]

theorem getD_takeWhile (P : Nat → Bool) (l : List Nat) (i : Nat) (h : i < (l.takeWhile P).length) :
    (l.takeWhile P).getD i 0 = l.getD i 0 := by
  obtain ⟨t, ht⟩ := List.takeWhile_prefix P (l := l)
  conv => rhs; rw [← ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem either_eq (byte lower upper : U8) :
    encoding.either byte lower upper ⦃ x => x = (byte.val == lower.val || byte.val == upper.val) ⦄ := by
  unfold encoding.either
  split
  · simp_all
  · simp only [WP.spec_ok]
    apply Bool.eq_iff_iff.2
    simp_all [u8_eq_iff]

def declared (s : List Nat) (b : Nat) : List Nat := (s.drop b).takeWhile encoding_name_character

theorem declared_getD (s : List Nat) (b i : Nat) (h : i < (declared s b).length) :
    (declared s b).getD i 0 = s.getD (b + i) 0 := by
  unfold declared at h ⊢
  rw [getD_takeWhile _ _ _ h, drop_getD]

theorem starts_utf_eq (source : Slice U8) (b : Usize) (h : b.val + 2 ≤ source.length) :
    encoding.starts_utf source b ⦃ x => x =
      (low 117 ((specSrc source).getD b.val 0) && low 116 ((specSrc source).getD (b.val + 1) 0) &&
        low 102 ((specSrc source).getD (b.val + 2) 0)) ⦄ := by
  rw [low_u, low_t, low_f]
  unfold encoding.starts_utf
  repeat' (first | (step with name.byte_at_getD as ⟨x, hx⟩) | (step with either_eq as ⟨y, hy⟩) | (step as ⟨j, hj⟩) | split)
  all_goals (try simp only [WP.spec_ok])
  all_goals (apply Bool.eq_iff_iff.2; simp_all)

theorem names_utf_8_eq (source : Slice U8) (b e : Usize) (hb : b.val ≤ source.length)
    (he : e.val = b.val + (declared (specSrc source) b.val).length) :
    encoding.names_utf_8 source b e ⦃ x => x = normal_utf_8.accepts (declared (specSrc source) b.val) ⦄ := by
  have hdl : b.val + (declared (specSrc source) b.val).length ≤ source.length := by
    unfold declared
    rw [← specSrc_length]
    exact scan_le _ _ _ (by rw [specSrc_length]; exact hb)
  rw [normal_utf_8_accepts]
  unfold encoding.names_utf_8
  step as ⟨width, hw⟩
  split
  next h5 =>
    have g : ∀ i, i < 5 → (declared (specSrc source) b.val).getD i 0 = (specSrc source).getD (b.val + i) 0 :=
      fun i hi => declared_getD _ _ _ (by scalar_tac)
    rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), Nat.add_zero]
    rw [low_u, low_t, low_f,
      dash_eq, dash_eq, eight_eq]
    step with starts_utf_eq source b (by scalar_tac) as ⟨u, hu⟩
    rw [low_u, low_t, low_f] at hu
    split
    next hut =>
      step as ⟨j3, hj3⟩
      step with name.byte_at_getD as ⟨x3, hx3⟩
      step with either_eq as ⟨y3, hy3⟩
      split
      next hyt =>
        step as ⟨j4, hj4⟩
        step with name.byte_at_getD as ⟨x4, hx4⟩
        simp only [u8_eq_iff]
        split
        next h8 =>
          split
          next hw5 =>
            simp only [WP.spec_ok]
            apply Bool.eq_iff_iff.2
            have hl5 : (declared (specSrc source) b.val).length = 5 := by
              have : width.val = 5 := by rw [hw5]; rfl
              scalar_tac
            simp_all
          next hw5 =>
            have hl6 : 5 < (declared (specSrc source) b.val).length := by
              have : width.val ≠ 5 := fun h => hw5 (UScalar.eq_of_val_eq (by rw [h]; rfl))
              scalar_tac
            step as ⟨j5, hj5⟩
            step with name.byte_at_getD as ⟨x5, hx5⟩
            step with either_eq as ⟨y5, hy5⟩
            apply Bool.eq_iff_iff.2
            have hne5 : ((declared (specSrc source) b.val).length == 5) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              scalar_tac
            rw [declared_getD _ _ _ hl6, hne5]
            simp_all
        next h8 =>
          simp only [WP.spec_ok]
          apply Bool.eq_iff_iff.2
          simp_all
      next hyf =>
        simp only [WP.spec_ok]
        apply Bool.eq_iff_iff.2
        simp_all
    next huf =>
      simp only [WP.spec_ok]
      apply Bool.eq_iff_iff.2
      simp_all
  next h5 =>
    simp only [WP.spec_ok]
    apply Bool.eq_iff_iff.2
    have : ¬ 5 ≤ (declared (specSrc source) b.val).length := by scalar_tac
    simp [this]

theorem names_utf8_eq (source : Slice U8) (b e : Usize) (hb : b.val ≤ source.length)
    (he : e.val = b.val + (declared (specSrc source) b.val).length) :
    encoding.names_utf8 source b e ⦃ x => x = utf8_alias.accepts (declared (specSrc source) b.val) ⦄ := by
  have hdl : b.val + (declared (specSrc source) b.val).length ≤ source.length := by
    unfold declared
    rw [← specSrc_length]
    exact scan_le _ _ _ (by rw [specSrc_length]; exact hb)
  rw [utf8_alias_accepts]
  unfold encoding.names_utf8
  step as ⟨width, hw⟩
  split
  next h4 =>
    have hl4 : (declared (specSrc source) b.val).length = 4 := by
      have : width.val = 4 := by rw [h4]; rfl
      scalar_tac
    have g : ∀ i, i < 4 → (declared (specSrc source) b.val).getD i 0 = (specSrc source).getD (b.val + i) 0 :=
      fun i hi => declared_getD _ _ _ (by scalar_tac)
    rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), Nat.add_zero, hl4]
    rw [low_u, low_t, low_f, low_8]
    step with starts_utf_eq source b (by scalar_tac) as ⟨u, hu⟩
    rw [low_u, low_t, low_f] at hu
    split
    next hut =>
      step as ⟨j3, hj3⟩
      step with name.byte_at_getD as ⟨x3, hx3⟩
      apply Bool.eq_iff_iff.2
      simp_all [u8_eq_iff]
    next huf =>
      simp only [WP.spec_ok]
      apply Bool.eq_iff_iff.2
      simp_all
  next h4 =>
    simp only [WP.spec_ok]
    apply Bool.eq_iff_iff.2
    have : (declared (specSrc source) b.val).length ≠ 4 := by
      intro h
      exact h4 (UScalar.eq_of_val_eq (by rw [hw, he]; simp [h]))
    simp [this]

theorem check_name_eq (source : Slice U8) (b e : Usize) (marked : Bool) (hb : b.val ≤ source.length)
    (he : e.val = b.val + (declared (specSrc source) b.val).length) :
    encoding.check_name source b e marked ⦃ r => specCheck r =
      if normal_utf_8.accepts (declared (specSrc source) b.val) ||
          !marked && utf8_alias.accepts (declared (specSrc source) b.val) then none
      else some (.UnsupportedEncoding b.val) ⦄ := by
  unfold encoding.check_name
  step with names_utf_8_eq source b e hb he as ⟨x, hx⟩
  split
  next hxt =>
    simp_all [specCheck]
  next hxf =>
    split
    next hm =>
      simp_all [specCheck, specErr]
    next hm =>
      step with names_utf8_eq source b e hb he as ⟨y, hy⟩
      split
      · simp_all [specCheck]
      · simp_all [specCheck, specErr]

end Proofs.Lexical.Lines
