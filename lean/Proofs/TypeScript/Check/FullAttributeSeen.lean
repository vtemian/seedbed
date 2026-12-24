import Proofs.TypeScript.Check.FullAttributeBytes
import Spec.TypeScript.Full.CheckAttributes
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.attribute.key

open Spec.TypeScript

def Plain (src : Source) (k : Key) : Prop :=
  k.second = none ∧ k.first.start.val ≤ k.first.stop.val ∧ k.first.stop.val ≤ src.length

private theorem plain_spec (src : Slice U8) (k : Key) :
    plain src k ⦃ r => r = true ↔ Plain (specSource src) k ⦄ := by
  obtain ⟨first, tail⟩ := k
  cases tail <;> simp [plain, Plain, core.option.Option.is_none, specSource, WP.spec_ok]
  split <;> simp <;> scalar_tac

private theorem flat (src : Slice U8) (a b : Key)
    (left : Plain (specSource src) a) (right : Plain (specSource src) b) :
    same_name src a.first b.first ⦃ r =>
      r = (a.bytes (specSource src) == b.bytes (specSource src)) ⦄ := by
  simp only [Key.bytes, Key.suffix, left.1, right.1, List.append_nil]
  exact same_name_spec src a.first b.first left.2 right.2

theorem equal_spec (src : Slice U8) (a b : Key) :
    equal src a b ⦃ r => r = (a.bytes (specSource src) == b.bytes (specSource src)) ⦄ := by
  rw [equal]
  apply WP.spec_bind (plain_spec src a)
  intro x hx
  cases x with
  | false => exact stream_spec src a b
  | true =>
    apply WP.spec_bind (plain_spec src b)
    intro y hy
    cases y with
    | false => exact stream_spec src a b
    | true => exact flat src a b (hx.mp rfl) (hy.mp rfl)

def visible (src : Source) (xs : List Key) : List Source :=
  (xs.map (Key.bytes src)).reverse

theorem visible_snoc (src : Source) (xs : List Key) (k : Key) :
    visible src (xs ++ [k]) = k.bytes src :: visible src xs := by
  simp [visible]

private theorem search (src : Slice U8) (xs : Slice Key) (k : Key) (i : Usize) :
    contains_loop src xs k i ⦃ r =>
      r = (visible (specSource src) (xs.val.drop i.val)).contains (k.bytes (specSource src)) ⦄ := by
  unfold contains_loop
  dsimp only
  split
  next =>
    have inside : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside]
    step as ⟨a, read⟩
    rw [← read]
    apply WP.spec_bind (equal_spec src a k)
    intro same hit
    have test : (visible (specSource src) (a :: xs.val.drop (i.val + 1))).contains
        (k.bytes (specSource src)) =
        (same || (visible (specSource src) (xs.val.drop (i.val + 1))).contains
          (k.bytes (specSource src))) := by
      apply Bool.eq_iff_iff.mpr
      simp [hit, visible]
      rw [or_comm]
      exact or_congr eq_comm Iff.rfl
    rw [test]
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨j, hj⟩
      rw [← hj]
      exact search src xs k j
    · exact (WP.spec_ok _).mpr rfl
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem contains_spec (src : Slice U8) (xs : alloc.vec.Vec Key) (k : Key) :
    contains src (alloc.vec.Vec.deref xs) k ⦃ r =>
      r = (visible (specSource src) xs.val).contains (k.bytes (specSource src)) ⦄ := by
  have h := search src (alloc.vec.Vec.deref xs) k 0#usize
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at h
  have deref : (alloc.vec.Vec.deref xs).val = xs.val := by simp [alloc.vec.Vec.deref]
  rw [deref] at h
  exact h

end seedbed_typescript.check.attribute.key
