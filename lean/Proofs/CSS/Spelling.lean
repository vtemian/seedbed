import Proofs.CSS.Run
import Spec.CSS.Spelling
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem Spelling.length_le {src : Source} {p q : Nat} {word : List Nat}
    (h : Spelling src p q word) : p + word.length ≤ q := by
  induction h with
  | empty => exact Nat.le_refl _
  | more hit _ ih =>
    have a := (runPoint_progress hit).1
    rw [List.length_cons]
    scalar_tac

theorem Spelling.matches {src : Source} {p q : Nat} {word : List Nat}
    (h : Spelling src p q word) : nameMatches src p q word = true := by
  induction h with
  | empty => simp [nameMatches]
  | @more p q s word hit rest ih =>
    have hlt : p < q := Nat.lt_of_lt_of_le (runPoint_progress hit).1
      (Nat.le_trans (Nat.le_add_right _ _) rest.length_le)
    simp [nameMatches, hlt, hit, ih]

theorem nameMatches_exact {src : Source} {p q : Nat} {word : List Nat} :
    nameMatches src p q word = true ↔ Spelling src p q word := by
  refine ⟨?_, Spelling.matches⟩
  induction word generalizing p with
  | nil =>
    simp only [nameMatches, beq_iff_eq]
    rintro rfl
    exact .empty
  | cons c word ih =>
    rw [nameMatches]
    split
    · split
      · simp
      next s hit =>
        split
        next eq =>
          subst c
          exact fun h => .more hit (ih h)
        · simp
    · simp

end Spec.CSS

namespace seedbed_css.spelling

@[step]
theorem ascii_lower_spec (c : U32) :
    ascii_lower c ⦃ r => r.val = Spec.CSS.asciiLower c.val ⦄ := by
  unfold ascii_lower
  split_ifs <;> simp [Spec.CSS.asciiLower]
  all_goals try step as ⟨d, hd⟩
  all_goals try split_ifs
  all_goals scalar_tac

theorem name_matches_loop_spec (src : Slice U8) (p stop : Usize) (word : Slice U8) (i : Usize) :
    name_matches_loop src p stop word i ⦃ r => r =
      Spec.CSS.nameMatches (specSource src) p.val stop.val ((word.val.drop i.val).map (·.val)) ⦄ := by
  unfold name_matches_loop
  dsimp only
  split
  · have hi : i.val < word.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi, List.map_cons, Spec.CSS.nameMatches]
    split
    · simp [show ¬ p.val < stop.val by scalar_tac]
    · rw [ite_eq_left (show p.val < stop.val by scalar_tac)]
      step as ⟨o, ho⟩
      simp only [run.specRun] at ho
      rw [← ho]
      cases o with
      | none => simp
      | some s =>
        step as ⟨d, hd⟩
        step as ⟨b, hb⟩
        simp only [Option.map_some, specScalar, ← hd, ← hb, lift,
          bne_iff_ne, ne_eq, u32_eq_iff]
        split
        next eq =>
          simp [eq, -List.map_drop]
          step as ⟨j, hj⟩
          rw [← hj]
          exact name_matches_loop_spec src s.next stop word j
        · simp_all
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp [Spec.CSS.nameMatches]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
termination_by word.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem name_matches_spec (src : Slice U8) (p stop : Usize) (word : Slice U8) :
    name_matches src p stop word ⦃ r => r =
      Spec.CSS.nameMatches (specSource src) p.val stop.val (specSource word) ⦄ := by
  simpa [name_matches, specSource] using name_matches_loop_spec src p stop word 0#usize

end seedbed_css.spelling
