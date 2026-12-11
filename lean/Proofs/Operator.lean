import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer

def Fits (second third : U8) (width : Usize) : Prop :=
  1 ≤ width.val ∧ width.val ≤ 3 ∧ (2 ≤ width.val → second ≠ 0#u8) ∧
  (3 ≤ width.val → third ≠ 0#u8)

theorem with_equal_spec (next : U8) (plain equal : token.TokenKind) (width : Usize)
    (hw : width.val ≤ 2) :
    with_equal next plain equal width ⦃ r =>
      r.2 = width ∨ (r.2.val = width.val + 1 ∧ next = 61#u8) ⦄ := by
  unfold with_equal
  split
  next hn =>
    step as ⟨i, hi⟩
    exact Or.inr ⟨hi, hn⟩
  next hn =>
    simp

theorem fits_one (second third : U8) : Fits second third 1#usize := by
  refine ⟨by simp, by simp, fun h => ?_, fun h => ?_⟩
  all_goals exact absurd h (by simp)

theorem fits_two (second third : U8) (hs : second ≠ 0#u8) : Fits second third 2#usize := by
  refine ⟨by simp, by simp, fun _ => hs, fun h => ?_⟩
  exact absurd h (by simp)

theorem fits_three (second third : U8) (hs : second ≠ 0#u8) (ht : third ≠ 0#u8) :
    Fits second third 3#usize :=
  ⟨by simp, by simp, fun _ => hs, fun _ => ht⟩

theorem fits_eq (second third : U8) (w v : Usize) (h : w.val = v.val) (hv : Fits second third v) :
    Fits second third w := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨by scalar_tac, by scalar_tac, fun hw => h3 (by scalar_tac), fun hw => h4 (by scalar_tac)⟩

theorem single_spec (second third : U8) (plain equal : token.TokenKind) :
    with_equal second plain equal 1#usize ⦃ r => Fits second third r.2 ⦄ := by
  apply WP.spec_mono (with_equal_spec second plain equal 1#usize (by simp))
  rintro r (h | ⟨h, hn⟩)
  · rw [h]
    exact fits_one second third
  · exact fits_eq second third _ 2#usize (by simpa using h) (fits_two second third (by rw [hn]; decide))

theorem double_spec (second third : U8) (plain equal : token.TokenKind) (hs : second ≠ 0#u8) :
    with_equal third plain equal 2#usize ⦃ r => Fits second third r.2 ⦄ := by
  apply WP.spec_mono (with_equal_spec third plain equal 2#usize (by simp))
  rintro r (h | ⟨h, hn⟩)
  · rw [h]
    exact fits_two second third hs
  · exact fits_eq second third _ 3#usize (by simpa using h)
      (fits_three second third hs (by rw [hn]; decide))

theorem paired_spec (second third mark : U8) (plain equal doubled doubledEqual : token.TokenKind)
    (hm : mark ≠ 0#u8) :
    (if second = mark then with_equal third doubled doubledEqual 2#usize
      else with_equal second plain equal 1#usize) ⦃ r => Fits second third r.2 ⦄ := by
  split
  next hs => exact double_spec second third doubled doubledEqual (by rw [hs]; exact hm)
  next => exact single_spec second third plain equal

theorem dot_spec (second third : U8) : dot second third ⦃ r => Fits second third r.2 ⦄ := by
  unfold dot
  split
  · split
    next hs ht =>
      simp only [WP.spec_ok]
      exact fits_three second third (by rw [hs]; decide) (by rw [ht]; decide)
    · simp only [WP.spec_ok]
      exact fits_one second third
  · simp only [WP.spec_ok]
    exact fits_one second third

theorem minus_spec (second third : U8) : minus second ⦃ r => Fits second third r.2 ⦄ := by
  unfold minus
  split
  next hs =>
    simp only [WP.spec_ok]
    exact fits_two second third (by rw [hs]; decide)
  next => exact single_spec second third _ _

theorem star_spec (second third : U8) : star second third ⦃ r => Fits second third r.2 ⦄ := by
  unfold star
  exact paired_spec second third 42#u8 _ _ _ _ (by decide)

theorem slash_spec (second third : U8) : slash second third ⦃ r => Fits second third r.2 ⦄ := by
  unfold slash
  exact paired_spec second third 47#u8 _ _ _ _ (by decide)

theorem less_spec (second third : U8) : less second third ⦃ r => Fits second third r.2 ⦄ := by
  unfold less
  exact paired_spec second third 60#u8 _ _ _ _ (by decide)

theorem greater_spec (second third : U8) :
    greater second third ⦃ r => Fits second third r.2 ⦄ := by
  unfold greater
  exact paired_spec second third 62#u8 _ _ _ _ (by decide)

theorem exclamation_spec (second third : U8) :
    exclamation second ⦃ r => match r with
      | some p => Fits second third p.2
      | none => True ⦄ := by
  unfold exclamation
  split
  next hs =>
    simp only [WP.spec_ok]
    exact fits_two second third (by rw [hs]; decide)
  next => simp

theorem operator_spec (first second third : U8) :
    operator first second third ⦃ r => match r with
      | some p => Fits second third p.2
      | none => True ⦄ := by
  unfold operator
  split
  all_goals first
    | (simp only [WP.spec_ok]; exact fits_one second third)
    | exact exclamation_spec second third
    | simp
    | (step with single_spec second third as ⟨p, hp⟩
       exact hp)
    | (step with dot_spec second third as ⟨p, hp⟩
       exact hp)
    | (step with minus_spec second third as ⟨p, hp⟩
       exact hp)
    | (step with star_spec second third as ⟨p, hp⟩
       exact hp)
    | (step with slash_spec second third as ⟨p, hp⟩
       exact hp)
    | (step with less_spec second third as ⟨p, hp⟩
       exact hp)
    | (step with greater_spec second third as ⟨p, hp⟩
       exact hp)

end seedbed_python.lexer
