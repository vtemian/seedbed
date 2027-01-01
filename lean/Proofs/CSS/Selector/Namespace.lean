import Proofs.CSS.Run
import Spec.CSS.Selector.Namespace
open Aeneas Aeneas.Std Result

namespace Spec.CSS.Selector

theorem sameName_nil (src : Source) (p stop : Nat) :
    sameName src p stop [] = decide (p = stop) := by
  unfold sameName
  rw [decode]
  split
  next lt =>
    cases h : runPoint src p .name with
    | none => simp [Nat.ne_of_lt lt]
    | some s => simp [(runPoint_progress h).1, Nat.ne_of_lt lt, Option.map_eq_some_iff]
  · split <;> simp [*]

theorem sameName_cons (src : Source) (p stop c : Nat) (word : List Nat) :
    sameName src p stop (c :: word) =
      if p < stop then
        match runPoint src p .name with
        | none => false
        | some s => if s.value = c then sameName src s.next stop word else false
      else false := by
  unfold sameName
  rw [decode]
  split
  · cases h : runPoint src p .name with
    | none => rfl
    | some s =>
      simp only [(runPoint_progress h).1, ↓reduceDIte]
      cases decode src s.next stop <;> by_cases eq : s.value = c <;> simp [eq]
  · split <;> rfl

end Spec.CSS.Selector

namespace seedbed_css.selectors.namespace

open Spec.CSS.Selector

def specName (word : alloc.vec.Vec U32) := word.val.map (·.val)

theorem same_name_loop_spec (src : Slice U8) (p stop : Usize) (word : Slice U32) (i : Usize) :
    same_name_loop src p stop word i ⦃ r => r =
      sameName (specSource src) p.val stop.val ((word.val.drop i.val).map (·.val)) ⦄ := by
  unfold same_name_loop
  dsimp only
  split
  · have hi : i.val < word.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi, List.map_cons, sameName_cons]
    split
    · simp [show ¬ p.val < stop.val by scalar_tac]
    · rw [ite_eq_left (show p.val < stop.val by scalar_tac)]
      step as ⟨o, ho⟩
      simp only [run.specRun] at ho
      rw [← ho]
      cases o with
      | none => simp
      | some s =>
        step as ⟨b, hb⟩
        simp only [Option.map_some, specScalar, ← hb, bne_iff_ne, ne_eq, u32_eq_iff]
        by_cases eq : s.value.val = b.val
        · simp [eq, -List.map_drop]
          step as ⟨j, hj⟩
          rw [← hj]
          exact same_name_loop_spec src s.next stop word j
        · simp [eq]
  · rw [List.drop_eq_nil_of_le (by scalar_tac), List.map_nil, sameName_nil]
    rw [WP.spec_ok]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
termination_by word.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem same_name_spec (src : Slice U8) (p stop : Usize) (word : Slice U32) :
    same_name src p stop word ⦃ r => r =
      sameName (specSource src) p.val stop.val (word.val.map (·.val)) ⦄ := by
  simpa [same_name] using same_name_loop_spec src p stop word 0#usize

theorem namespace_bound_loop_spec (src : Slice U8) (p stop : Usize)
    (names : Slice (alloc.vec.Vec U32)) (i : Usize) :
    namespace_bound_loop src p stop names i ⦃ r => r =
      ((names.val.drop i.val).map specName).any (sameName (specSource src) p.val stop.val) ⦄ := by
  unfold namespace_bound_loop
  dsimp only
  split
  · have hi : i.val < names.val.length := by scalar_tac
    step as ⟨v, hv⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons hi, ← hv, List.map_cons, List.any_cons]
    have eq : b = sameName (specSource src) p.val stop.val (specName v) := by
      simpa [alloc.vec.Vec.deref, specName] using hb
    rw [← eq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨j, hj⟩
      rw [← hj]
      exact namespace_bound_loop_spec src p stop names j
    · exact (WP.spec_ok _).mpr rfl
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by names.val.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem namespace_bound_spec (src : Slice U8) (p stop : Usize) (names : Slice (alloc.vec.Vec U32)) :
    namespace_bound src p stop names ⦃ r => r =
      namespaceBound (specSource src) p.val stop.val (names.val.map specName) ⦄ := by
  unfold namespace_bound namespaceBound
  split
  · simp [show ¬ p.val < stop.val by scalar_tac]
  · simpa [show p.val < stop.val by scalar_tac] using namespace_bound_loop_spec src p stop names 0#usize

end seedbed_css.selectors.namespace
