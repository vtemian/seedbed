import Spec.TypeScript.Combinators

namespace Spec.TypeScript.Initial

inductive Repeated {α : Type} (step : Nat → Reply α) : Nat → List α → Nat → Derivation → Prop where
  | stop {p} : step p = .fail .miss → Repeated step p [] p {}
  | next {p x q first xs last rest} : step p = .hit x q first → p < q →
      Repeated step q xs last rest → Repeated step p (x :: xs) last (first.append rest)

variable {α : Type} {step : Nat → Reply α} {pos n : Nat} {xs : List α} {stop : Nat} {tr : Derivation}

theorem Repeated.bounds (h : Repeated step pos xs stop tr) : pos + xs.length ≤ stop := by
  induction h with
  | stop => exact Nat.le_refl _
  | next _ hp _ ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right hp _) ih

theorem Repeated.last_miss (h : Repeated step pos xs stop tr) : step stop = .fail .miss := by
  induction h with
  | stop hs => exact hs
  | next _ _ _ ih => exact ih

theorem gather_hit_iff :
    gather step pos n = .hit xs stop tr ↔ xs.length < n ∧ Repeated step pos xs stop tr := by
  constructor
  · intro h
    induction n generalizing pos xs stop tr with
    | zero => cases h
    | succ n ih =>
      rw [gather] at h
      split at h
      next hs =>
        cases h
        exact ⟨Nat.zero_lt_succ _, .stop hs⟩
      · contradiction
      next x q first hs =>
        split at h
        · contradiction
        next hp =>
          split at h
          · contradiction
          next ys last rest hr =>
            cases h
            obtain ⟨hl, ht⟩ := ih hr
            exact ⟨Nat.succ_lt_succ hl, .next hs (Nat.lt_of_not_ge hp) ht⟩
  · rintro ⟨hl, hr⟩
    induction hr generalizing n with
    | stop hs =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hl)
      | succ => rw [gather, hs]
    | next hs hp _ ih =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hl)
      | succ n =>
        simp only [gather, hs, ite_eq_right (Nat.not_le.mpr hp), ih (Nat.lt_of_succ_lt_succ hl)]

theorem Repeated.unique {ys : List α} {last : Nat} {rest : Derivation}
    (h : Repeated step pos xs stop tr) (h' : Repeated step pos ys last rest) :
    xs = ys ∧ stop = last ∧ tr = rest := by
  let bound := max xs.length ys.length
  have left : gather step pos (bound + 1) = .hit xs stop tr :=
    gather_hit_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_max_left _ _), h⟩
  have right : gather step pos (bound + 1) = .hit ys last rest :=
    gather_hit_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_max_right _ _), h'⟩
  exact Reply.hit.inj (left.symm.trans right)

theorem gather_mono {more : Nat} (hd : n ≤ more)
    (h : gather step pos n ≠ .fail .noProgress) :
    gather step pos more = gather step pos n := by
  induction n generalizing pos more with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    cases more with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hd)
    | succ m =>
      rw [gather] at h
      rw [gather, gather]
      split
      · rfl
      · rfl
      next v q first hs =>
        by_cases hp : q ≤ pos
        · simp only [hp, ↓reduceIte]
        · have rest : gather step q n ≠ .fail .noProgress := by
            intro he
            exact h (by simp only [hs, ite_eq_right hp, he])
          rw [ih (Nat.le_of_succ_le_succ hd) rest]

end Spec.TypeScript.Initial
