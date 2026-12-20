import Spec.TypeScript.Lexical.RegexpText

namespace Spec.TypeScript

def regexpClassStep (src : Source) (origin pos : Nat) : RegexpStepResult :=
  if (matchBytes src pos [93]).isSome then .ok none else regexpText src origin pos

theorem regexpClassStep_progress (src : Source) (origin : Nat) :
    RegexpProgress src (regexpClassStep src origin) := by
  intro pos next h
  unfold regexpClassStep at h
  split at h
  · cases h
  · exact regexpText_progress src origin h

def regexpClass (src : Source) (origin pos : Nat) : RegexpStepResult :=
  match matchBytes src pos [91] with
  | none => .ok none
  | some start =>
    (regexpRun src (regexpClassStep src origin) (regexpClassStep_progress src origin) start).map
      fun close => some (close + 1)

variable {src : Source} {origin pos stop : Nat}

theorem regexpClassStep_none :
    regexpClassStep src origin pos = .ok none ↔ (matchBytes src pos [93]).isSome = true := by
  cases h : matchBytes src pos [93] <;> simp [regexpClassStep, h, regexpText_ne_none]

theorem regexpClass_none :
    regexpClass src origin pos = .ok none ↔ matchBytes src pos [91] = none := by
  cases h : matchBytes src pos [91] <;> simp [regexpClass, h, Except.map]
  split <;> simp

theorem regexpClass_ok :
    regexpClass src origin pos = .ok (some stop) ↔
      ∃ start close, matchBytes src pos [91] = some start ∧
        RegexpSteps (regexpClassStep src origin) start close ∧
        matchBytes src close [93] = some stop := by
  constructor
  · intro h
    unfold regexpClass at h
    split at h
    · cases h
    next start ho =>
      unfold Except.map at h
      split at h
      · cases h
      next close hs =>
        cases h
        obtain ⟨steps, he⟩ := regexpRun_ok.mp hs
        obtain ⟨last, hc⟩ := Option.isSome_iff_exists.mp (regexpClassStep_none.mp he)
        have hl : last = close + 1 := (matchBytes_bounds hc).1
        exact ⟨start, close, ho, steps, hl ▸ hc⟩
  · rintro ⟨start, close, ho, steps, hc⟩
    have h := (regexpRun_ok (progress := regexpClassStep_progress src origin)).mpr
      ⟨steps, regexpClassStep_none.mpr (Option.isSome_iff_exists.mpr ⟨stop, hc⟩)⟩
    rw [regexpClass, ho, (matchBytes_bounds hc).1]
    simp [h, Except.map]

theorem regexpClass_progress (src : Source) (origin : Nat) :
    RegexpProgress src (regexpClass src origin) := by
  intro pos stop h
  obtain ⟨start, close, ho, steps, hc⟩ := regexpClass_ok.mp h
  obtain ⟨hs, hb⟩ := matchBytes_bounds ho
  have hl := (steps.bounds (regexpClassStep_progress src origin) (hb (by decide))).1
  obtain ⟨he, hu⟩ := matchBytes_bounds hc
  have hp : pos < start := by rw [hs]; exact Nat.lt_succ_self _
  have hq : close < stop := by rw [he]; exact Nat.lt_succ_self _
  exact ⟨Nat.lt_of_lt_of_le hp (Nat.le_trans hl (Nat.le_of_lt hq)), hu (by decide)⟩

end Spec.TypeScript
