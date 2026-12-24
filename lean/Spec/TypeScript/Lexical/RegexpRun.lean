import Spec.TypeScript.Token

namespace Spec.TypeScript

abbrev RegexpStepResult := Except Diagnostic (Option Nat)

def RegexpProgress (src : Source) (step : Nat → RegexpStepResult) : Prop :=
  ∀ {pos next}, step pos = .ok (some next) → pos < next ∧ next ≤ src.length

def regexpRun (src : Source) (step : Nat → RegexpStepResult) (progress : RegexpProgress src step)
    (pos : Nat) : Except Diagnostic Nat :=
  match _h : step pos with
  | .error d => .error d
  | .ok none => .ok pos
  | .ok (some next) => regexpRun src step progress next
termination_by src.length - pos
decreasing_by
  obtain ⟨hl, hh⟩ := progress _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

inductive RegexpSteps (step : Nat → RegexpStepResult) : Nat → Nat → Prop
  | nil {pos} : RegexpSteps step pos pos
  | cons {pos next stop} : step pos = .ok (some next) →
      RegexpSteps step next stop → RegexpSteps step pos stop

variable {src : Source} {step : Nat → RegexpStepResult} {progress : RegexpProgress src step}
  {pos stop : Nat} {d : Diagnostic}

private theorem regexpRun_result (progress : RegexpProgress src step) (pos : Nat) :
    match regexpRun src step progress pos with
    | .ok stop => RegexpSteps step pos stop ∧ step stop = .ok none
    | .error d => ∃ stop, RegexpSteps step pos stop ∧ step stop = .error d := by
  fun_induction regexpRun src step progress pos
  case case1 p d he => exact ⟨p, .nil, he⟩
  case case2 p he => exact ⟨.nil, he⟩
  case case3 p q hq ih =>
    cases h : regexpRun src step progress q <;> rw [h] at ih
    · obtain ⟨last, hs, he⟩ := ih
      exact ⟨last, .cons hq hs, he⟩
    · exact ⟨.cons hq ih.1, ih.2⟩

theorem regexpRun_ok :
    regexpRun src step progress pos = .ok stop ↔ RegexpSteps step pos stop ∧ step stop = .ok none := by
  constructor
  · intro h
    have hr := regexpRun_result progress pos
    rw [h] at hr
    exact hr
  · rintro ⟨hs, he⟩
    induction hs with
    | nil => rw [regexpRun.eq_def src step progress, he]
    | cons h _ ih => rw [regexpRun.eq_def src step progress, h]; exact ih he

theorem regexpRun_error :
    regexpRun src step progress pos = .error d ↔
      ∃ last, RegexpSteps step pos last ∧ step last = .error d := by
  constructor
  · intro h
    have hr := regexpRun_result progress pos
    rw [h] at hr
    exact hr
  · rintro ⟨last, hs, he⟩
    induction hs with
    | nil => rw [regexpRun.eq_def src step progress, he]
    | cons h _ ih => rw [regexpRun.eq_def src step progress, h]; exact ih he

theorem RegexpSteps.bounds (hs : RegexpSteps step pos stop) (advance : RegexpProgress src step)
    (hp : pos ≤ src.length) :
    pos ≤ stop ∧ stop ≤ src.length := by
  induction hs with
  | nil => exact ⟨Nat.le_refl _, hp⟩
  | cons he _ ih =>
    obtain ⟨hl, hh⟩ := advance he
    exact ⟨Nat.le_trans (Nat.le_of_lt hl) (ih hh).1, (ih hh).2⟩

theorem regexpRun_bounds (hp : pos ≤ src.length) (h : regexpRun src step progress pos = .ok stop) :
    pos ≤ stop ∧ stop ≤ src.length :=
  (regexpRun_ok.mp h).1.bounds progress hp

end Spec.TypeScript
