import Spec.TypeScript.Eval
import Spec.TypeScript.Repeated
import Spec.TypeScript.Through

namespace Spec.TypeScript.Initial.Cost

def gatherRequests {α} (step : Nat → Reply α) (charge : Nat → Nat) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    charge pos + match step pos with
      | .fail _ => 0
      | .hit _ q _ => if q ≤ pos then 0 else gatherRequests step charge q n

theorem gatherRequests_bound {α : Type} {step : Nat → Reply α} {charge : Nat → Nat} {b : Nat}
    (h : ∀ p, charge p ≤ b) (pos fuel : Nat) : gatherRequests step charge pos fuel ≤ fuel * b := by
  induction fuel generalizing pos with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [gatherRequests, Nat.succ_mul, Nat.add_comm (n * b)]
    apply Nat.add_le_add (h pos)
    split
    · exact Nat.zero_le _
    next _ q _ _ =>
      split
      · exact Nat.zero_le _
      · exact ih q

theorem gatherRequests_hit {α : Type} {step : Nat → Reply α} {pos fuel stop : Nat}
    {xs : List α} {tr : Derivation} (h : gather step pos fuel = .hit xs stop tr) :
    gatherRequests step (fun _ => 1) pos fuel = xs.length + 1 := by
  obtain ⟨hl, hr⟩ := gather_hit_iff.mp h
  clear h
  induction hr generalizing fuel with
  | stop hs =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hl)
    | succ => rw [gatherRequests, hs]; rfl
  | next hs hp _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ hl)
    | succ =>
      simp only [gatherRequests, hs, ite_eq_right (Nat.not_le.mpr hp),
        ih (Nat.lt_of_succ_lt_succ hl), List.length_cons, Nat.one_add]

def gatherThroughRequests {α} (done : α → Bool) (step : Nat → Reply α) (charge : Nat → Nat)
    (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    charge pos + match step pos with
      | .fail _ => 0
      | .hit value q _ =>
        if q ≤ pos then 0 else if done value then 0 else gatherThroughRequests done step charge q n

theorem gatherThroughRequests_bound {α : Type} {done : α → Bool} {step : Nat → Reply α}
    {charge : Nat → Nat} {b : Nat} (h : ∀ p, charge p ≤ b) (pos fuel : Nat) :
    gatherThroughRequests done step charge pos fuel ≤ fuel * b := by
  induction fuel generalizing pos with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [gatherThroughRequests, Nat.succ_mul, Nat.add_comm (n * b)]
    apply Nat.add_le_add (h pos)
    split
    · exact Nat.zero_le _
    next _ q _ _ =>
      split
      · exact Nat.zero_le _
      split
      · exact Nat.zero_le _
      · exact ih q

theorem gatherThroughRequests_hit {α : Type} {done : α → Bool} {step : Nat → Reply α}
    {pos fuel stop : Nat} {xs : List α} {tr : Derivation}
    (h : gatherThrough done step pos fuel = .hit xs stop tr) :
    gatherThroughRequests done step (fun _ => 1) pos fuel = xs.length := by
  obtain ⟨hl, hr⟩ := gatherThrough_hit_iff.mp h
  clear h
  induction hr generalizing fuel with
  | stop hs hp hd =>
    cases fuel with
    | zero => cases hl
    | succ =>
      simp only [gatherThroughRequests, hs, ite_eq_right (Nat.not_le.mpr hp), ite_eq_left hd,
        Nat.add_zero, List.length_singleton]
  | next hs hp hd _ ih =>
    cases fuel with
    | zero => cases hl
    | succ =>
      simp only [gatherThroughRequests, hs, ite_eq_right (Nat.not_le.mpr hp),
        ite_eq_right (Bool.eq_false_iff.mp hd), ih (Nat.le_of_succ_le_succ hl),
        List.length_cons, Nat.one_add]

end Spec.TypeScript.Initial.Cost
