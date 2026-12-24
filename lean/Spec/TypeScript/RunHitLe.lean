import Spec.TypeScript.Repeated
import Spec.TypeScript.Through
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial

private def Forward {α : Type} (p : Nat) (r : Reply α) : Prop :=
  ∀ a q trace, r = .hit a q trace → p ≤ q

private theorem eval_forward {Out} {src : Source} {call : Call Out}
    (hv : ∀ r (c : Context) p, Forward p (call r c p))
    {owner : Rule} {α : Type} (e : Form Out owner α) (c : Context) (p : Nat) :
    Forward p (eval src call c p e) := by
  induction e generalizing c p <;> intro a q trace h <;> rw [eval] at h
  case here | context | source => cases h; exact Nat.le_refl _
  case peek | numberAhead | stringAhead | malformedToken =>
    split at h <;> cases h
    exact Nat.le_refl _
  case tok =>
    split at h
    · contradiction
    next t hs =>
      split at h
      next hh =>
        cases h
        exact Nat.le_of_lt (scan_progress hs hh.2).1
      · contradiction
  case name =>
    split at h
    · contradiction
    next t hs =>
      split at h
      next hh =>
        split at h
        · contradiction
        cases h
        exact Nat.le_of_lt (scan_progress hs hh.2).1
      · contradiction
  case ref r => exact hv r c p a q trace h
  case within scope _ ih => exact ih (c.enter scope) p a q trace h
  case seq _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p v j xs he
      split at h
      · contradiction
      next w k ys hr =>
        cases h
        exact Nat.le_trans hs (ir c j w _ ys hr)
  case scopedSeq scope _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p v j xs he
      split at h
      · contradiction
      next w k ys hr =>
        cases h
        exact Nat.le_trans hs (ir (c.enter (scope v)) j w _ ys hr)
  case suffix _ _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p v j xs he
      split at h
      · split at h
        · cases h; exact hs
        · contradiction
        next w k ys hr =>
          cases h
          exact Nat.le_trans hs (ir c j w _ ys hr)
      · cases h; exact hs
  case map _ _ ih =>
    split at h
    · contradiction
    next v j xs he => cases h; exact ih c p v _ _ he
  case tag _ _ ih =>
    split at h
    · split at h
      · contradiction
      next v j xs he => cases h; exact ih c p _ _ xs he
    · contradiction
  case guard _ _ ih | validate _ _ ih =>
    split at h
    · contradiction
    next v j xs he =>
      split at h
      · cases h; exact ih c p _ _ _ he
      · contradiction
  case choice _ _ il ir =>
    split at h
    · exact ir c p a q trace h
    · exact il c p a q trace h
  case look _ _ | observe _ _ =>
    split at h
    · contradiction
    · cases h; exact Nat.le_refl _
  case attempt _ ih =>
    split at h
    · contradiction
    · exact ih c p a q trace h
  case cut _ ih =>
    split at h
    · contradiction
    · exact ih c p a q trace h
  case many =>
    exact Nat.le_trans (Nat.le_add_right p _) (gather_hit_iff.mp h).2.bounds
  case through =>
    exact Nat.le_trans (Nat.le_add_right p _) (gatherThrough_hit_iff.mp h).2.bounds

private theorem runFrom_forward {Out} (grammar : Grammar Out) (src : Source)
    (n : Nat) (entry : Option Nat) (r : Rule) (c : Context) (p : Nat) :
    Forward p (runFrom grammar src n entry r c p) := by
  induction n generalizing entry r c p with
  | zero => intro a q trace h; cases h
  | succ n ih =>
    simp only [runFrom]
    split
    · intro a q trace h; cases h
    · exact eval_forward (ih _) _ c p

theorem runFrom_hit_le {Out} {grammar : Grammar Out} {src : Source} {n : Nat}
    {entry : Option Nat} {r : Rule} {c : Context} {pos stop : Nat} {v : Out r} {tr : Derivation}
    (hit : runFrom grammar src n entry r c pos = .hit v stop tr) : pos ≤ stop :=
  runFrom_forward grammar src n entry r c pos v stop tr hit

theorem run_hit_le {Out} {grammar : Grammar Out} {src : Source} {n : Nat}
    {r : Rule} {c : Context} {pos stop : Nat} {v : Out r} {tr : Derivation}
    (hit : run grammar src n r c pos = .hit v stop tr) : pos ≤ stop :=
  runFrom_forward grammar src n none r c pos v stop tr hit

end Spec.TypeScript.Initial
