import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial

inductive Through {α : Type} (done : α → Bool) (step : Nat → Reply α) :
    Nat → List α → Nat → Derivation → Prop where
  | stop {p x q first} : step p = .hit x q first → p < q → done x = true →
      Through done step p [x] q first
  | next {p x q first xs last rest} : step p = .hit x q first → p < q → done x = false →
      Through done step q xs last rest → Through done step p (x :: xs) last (first.append rest)

variable {α : Type} {done : α → Bool} {step : Nat → Reply α} {pos n stop : Nat}
  {xs : List α} {tr : Derivation}

theorem Through.bounds (h : Through done step pos xs stop tr) : pos + xs.length ≤ stop := by
  induction h with
  | stop _ hp _ => exact hp
  | next _ hp _ _ ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right hp _) ih

theorem Through.last_done (h : Through done step pos xs stop tr) :
    ∃ init last, xs = init ++ [last] ∧ (∀ x ∈ init, done x = false) ∧ done last = true := by
  induction h with
  | stop _ _ hd => exact ⟨[], _, rfl, by simp, hd⟩
  | next _ _ hd _ ih =>
    obtain ⟨ys, y, rfl, hi, hy⟩ := ih
    exact ⟨_ :: ys, y, rfl, by simpa [hd] using hi, hy⟩

theorem gatherThrough_hit_iff :
    gatherThrough done step pos n = .hit xs stop tr ↔ xs.length ≤ n ∧ Through done step pos xs stop tr := by
  constructor
  · intro h
    induction n generalizing pos xs stop tr with
    | zero => cases h
    | succ n ih =>
      rw [gatherThrough] at h
      split at h
      · contradiction
      next x q first hs =>
        split at h
        · contradiction
        next hp =>
          split at h
          next hd =>
            cases h
            exact ⟨Nat.succ_le_succ (Nat.zero_le _), .stop hs (Nat.lt_of_not_ge hp) hd⟩
          next hd =>
            split at h
            · contradiction
            next ys last rest hr =>
              cases h
              obtain ⟨hl, ht⟩ := ih hr
              exact ⟨Nat.succ_le_succ hl, .next hs (Nat.lt_of_not_ge hp) (Bool.eq_false_iff.mpr hd) ht⟩
  · rintro ⟨hl, hr⟩
    induction hr generalizing n with
    | stop hs hp hd =>
      cases n with
      | zero => cases hl
      | succ => simp only [gatherThrough, hs, ite_eq_right (Nat.not_le.mpr hp), ite_eq_left hd]
    | next hs hp hd _ ih =>
      cases n with
      | zero => cases hl
      | succ n =>
        simp only [gatherThrough, hs, ite_eq_right (Nat.not_le.mpr hp),
          ite_eq_right (Bool.eq_false_iff.mp hd), ih (Nat.le_of_succ_le_succ hl)]

theorem eval_through_hit {Out r} {src : Source} {call : Call Out} {ctx : Context} {a : Form Out r α} :
    eval src call ctx pos (.through done a) = .hit xs stop tr ↔
      xs.length ≤ src.length - pos + 1 ∧ Through done (fun p => eval src call ctx p a) pos xs stop tr := by
  rw [eval, gatherThrough_hit_iff]

end Spec.TypeScript.Initial
