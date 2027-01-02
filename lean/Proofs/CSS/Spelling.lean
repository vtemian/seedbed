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

theorem Spelling.prefixEnd {src : Source} {p q stop : Nat} {word : List Nat}
    (h : Spelling src p q word) (bound : q ≤ stop) :
    namePrefixEnd src p stop word = some q := by
  induction h with
  | empty => simp [namePrefixEnd, bound]
  | @more p q s word hit rest ih =>
    have le : s.next ≤ q := Nat.le_trans (Nat.le_add_right _ _) rest.length_le
    have lt := Nat.lt_of_lt_of_le (runPoint_progress hit).1 (Nat.le_trans le bound)
    simp [namePrefixEnd, lt, hit, ih bound]

theorem namePrefixEnd_exact {src : Source} {p q stop : Nat} {word : List Nat} :
    namePrefixEnd src p stop word = some q ↔ Spelling src p q word ∧ q ≤ stop := by
  refine ⟨?_, fun h => h.1.prefixEnd h.2⟩
  induction word generalizing p with
  | nil =>
    rw [namePrefixEnd]
    split
    next le =>
      intro eq
      cases eq
      exact ⟨.empty, le⟩
    · simp
  | cons c word ih =>
    rw [namePrefixEnd]
    split
    · split
      · simp
      next s hit =>
        split
        next eq =>
          subst c
          intro h
          exact ⟨.more hit (ih h).1, (ih h).2⟩
        · simp
    · simp

theorem namePrefixEnd_full {src : Source} {p stop : Nat} {word : List Nat} :
    namePrefixEnd src p stop word = some stop ↔ nameMatches src p stop word := by
  simp [namePrefixEnd_exact, nameMatches_exact]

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

theorem name_prefix_end_loop_spec (src : Slice U8) (p stop : Usize) (word : Slice U8) (i : Usize) :
    name_prefix_end_loop src p stop word i ⦃ r => r.map (·.val) =
      Spec.CSS.namePrefixEnd (specSource src) p.val stop.val ((word.val.drop i.val).map (·.val)) ⦄ := by
  unfold name_prefix_end_loop
  dsimp only
  split
  · have hi : i.val < word.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi, List.map_cons, Spec.CSS.namePrefixEnd]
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
        simp only [Option.map_some, specScalar, ← hd, ← hb, lift, u32_eq_iff]
        split
        next eq =>
          simp [eq, -List.map_drop]
          step as ⟨j, hj⟩
          rw [← hj]
          exact name_prefix_end_loop_spec src s.next stop word j
        · simp_all
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    split
    · simp [Spec.CSS.namePrefixEnd, show p.val ≤ stop.val by scalar_tac]
    · simp [Spec.CSS.namePrefixEnd, show ¬ p.val ≤ stop.val by scalar_tac]
termination_by word.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem name_prefix_end_spec (src : Slice U8) (p stop : Usize) (word : Slice U8) :
    name_prefix_end src p stop word ⦃ r => r.map (·.val) =
      Spec.CSS.namePrefixEnd (specSource src) p.val stop.val (specSource word) ⦄ := by
  simpa [name_prefix_end, specSource] using name_prefix_end_loop_spec src p stop word 0#usize

@[step]
theorem name_matches_spec (src : Slice U8) (p stop : Usize) (word : Slice U8) :
    name_matches src p stop word ⦃ r => r =
      Spec.CSS.nameMatches (specSource src) p.val stop.val (specSource word) ⦄ := by
  unfold name_matches
  step as ⟨q, hq⟩
  cases q <;> simp only [WP.spec_ok] <;> apply Bool.eq_iff_iff.mpr <;>
    rw [← Spec.CSS.namePrefixEnd_full, ← hq]
  · simp
  · simp only [decide_eq_true_eq, Option.map_some, Option.some.injEq]
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

end seedbed_css.spelling
