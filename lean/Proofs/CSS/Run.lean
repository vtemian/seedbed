import Proofs.CSS.Escape
import Spec.CSS.Run
open Aeneas Aeneas.Std Result

namespace Spec.CSS

theorem readEscaped_bounds {src : Source} {p : Nat} (h : p ≤ src.length) :
    p ≤ (readEscaped src p).next ∧ (readEscaped src p).next ≤ src.length := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · rw [readEscaped, peek_end (Nat.le_refl _)]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨a, b⟩ := readEscaped_progress lt
    exact ⟨a.le, b⟩

theorem runPoint_progress {src : Source} {p : Nat} {s : Scalar} {k : Run}
    (h : runPoint src p k = some s) : p < s.next ∧ s.next ≤ src.length := by
  have hp : p < src.length := by
    apply Nat.lt_of_not_ge
    intro he
    cases k <;> rw [runPoint, peek_end he] at h <;> contradiction
  obtain ⟨lo, hi⟩ := peek_progress hp
  obtain ⟨a, b⟩ := readEscaped_bounds hi
  cases k <;> simp only [runPoint] at h <;> split_ifs at h <;> cases h
  all_goals first | exact ⟨lo, hi⟩ | exact ⟨Nat.lt_of_lt_of_le lo a, b⟩

theorem runEnd_step (src : Source) (p : Nat) (k : Run) :
    runEnd src p k = match runPoint src p k with
      | none => p
      | some s => runEnd src s.next k := by
  rw [runEnd]
  cases h : runPoint src p k with
  | none => rfl
  | some s => simp [runPoint_progress h]

theorem runEnd_complete (src : Source) (p : Nat) (k : Run) :
    RunPrefix src k p (runEnd src p k) ∧ runPoint src (runEnd src p k) k = none := by
  rw [runEnd_step]
  cases h : runPoint src p k with
  | none => exact ⟨.empty, h⟩
  | some s =>
    obtain ⟨lo, hi⟩ := runPoint_progress h
    obtain ⟨pre, stop⟩ := runEnd_complete src s.next k
    exact ⟨.more h pre, stop⟩
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

theorem runEnd_bounds {src : Source} {p : Nat} (hp : p ≤ src.length) (k : Run) :
    p ≤ runEnd src p k ∧ runEnd src p k ≤ src.length := by
  generalize he : runEnd src p k = q
  have h := (runEnd_complete src p k).1
  rw [he] at h
  clear he
  induction h with
  | empty => exact ⟨Nat.le_refl _, hp⟩
  | more hit _ ih =>
    obtain ⟨lo, hi⟩ := runPoint_progress hit
    exact ⟨Nat.le_trans lo.le (ih hi).1, (ih hi).2⟩

theorem runEnd_longest {src : Source} {p q : Nat} {k : Run} (h : RunPrefix src k p q) :
    q ≤ runEnd src p k := by
  induction h with
  | @empty p =>
    rcases Nat.le_total p src.length with hp | hp
    · exact (runEnd_bounds hp k).1
    · have he : runPoint src p k = none := by cases k <;> rw [runPoint, peek_end hp] <;> rfl
      rw [runEnd_step, he]
  | more hit _ ih => rw [runEnd_step, hit]; exact ih

end Spec.CSS

namespace seedbed_css.run

def specRun : CssRun → Spec.CSS.Run
  | .Name => .name
  | .Digits => .digits
  | .Spaces => .spaces

@[step]
theorem digit_spec (c : U32) : digit c ⦃ r => r = Spec.CSS.digit c.val ⦄ := by
  unfold digit
  split_ifs <;> simp_all [Spec.CSS.digit, Spec.CSS.between]

@[step]
theorem name_code_spec (c : U32) : name_code c ⦃ r => r = Spec.CSS.nameCode c.val ⦄ := by
  unfold name_code Spec.CSS.nameCode
  split
  · simp [show c.val = 45 by scalar_tac]
  · step as ⟨b, hb⟩
    have he : (c.val == 45) = false := by simp; scalar_tac
    rw [he, ← hb]
    cases b
    · exact identifier.name_start_spec c
    · simp

@[step]
theorem run_point_spec (src : Slice U8) (p : Usize) (k : CssRun) :
    run_point src p k ⦃ r => r.map specScalar =
      Spec.CSS.runPoint (specSource src) p.val (specRun k) ⦄ := by
  unfold run_point Spec.CSS.runPoint
  step as ⟨s, hs⟩
  rw [← hs]
  cases k
  case Name =>
    step as ⟨b, hb⟩
    simp only [specRun, show (specScalar s).value = s.value.val from rfl, ← hb]
    split
    · simp [*]
    · step as ⟨e, he⟩
      simp only [← he]
      split
      · step as ⟨t, ht⟩
        simp only [Option.map_some, Option.some.injEq]
        exact ht
      · simp [*]
  all_goals
    step as ⟨b, hb⟩
    cases b <;> simp [specRun, specScalar, ← hb]

theorem run_end_loop_spec (src : Slice U8) (p : Usize) (k : CssRun) :
    run_end_loop k src p ⦃ r => r.val = Spec.CSS.runEnd (specSource src) p.val (specRun k) ⦄ := by
  unfold run_end_loop
  step as ⟨o, ho⟩
  rw [Spec.CSS.runEnd_step, ← ho]
  cases o with
  | none => simp
  | some s =>
    have h : Spec.CSS.runPoint (specSource src) p.val (specRun k) = some (specScalar s) := ho.symm
    obtain ⟨lo, hi⟩ := Spec.CSS.runPoint_progress h
    exact run_end_loop_spec src s.next k
termination_by (specSource src).length - p.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

@[step]
theorem run_end_spec (src : Slice U8) (p : Usize) (k : CssRun) :
    run_end src p k ⦃ r => r.val = Spec.CSS.runEnd (specSource src) p.val (specRun k) ⦄ :=
  run_end_loop_spec src p k

theorem run_end_longest (src : Slice U8) (p : Usize) (k : CssRun) :
    run_end src p k ⦃ r => Spec.CSS.RunPrefix (specSource src) (specRun k) p.val r.val ∧
      ∀ q, Spec.CSS.RunPrefix (specSource src) (specRun k) p.val q → q ≤ r.val ⦄ := by
  apply WP.spec_mono (run_end_spec src p k)
  intro r hr
  rw [hr]
  exact ⟨(Spec.CSS.runEnd_complete _ _ _).1, fun _ h => Spec.CSS.runEnd_longest h⟩

end seedbed_css.run
