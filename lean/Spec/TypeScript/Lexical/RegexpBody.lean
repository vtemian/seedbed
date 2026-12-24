import Spec.TypeScript.Lexical.RegexpClass

namespace Spec.TypeScript

def regexpBodyStep (src : Source) (origin pos : Nat) : RegexpStepResult :=
  if (matchBytes src pos [47]).isSome then .ok none
  else match regexpClass src origin pos with
    | .ok none => regexpText src origin pos
    | result => result

theorem regexpBodyStep_progress (src : Source) (origin : Nat) :
    RegexpProgress src (regexpBodyStep src origin) := by
  intro pos next h
  unfold regexpBodyStep at h
  split at h
  · cases h
  split at h
  · exact regexpText_progress src origin h
  · exact regexpClass_progress src origin h

theorem regexpBodyStep_none {src : Source} {origin pos : Nat} :
    regexpBodyStep src origin pos = .ok none ↔ matchBytes src pos [47] = some (pos + 1) := by
  cases h : matchBytes src pos [47] with
  | none =>
    simp [regexpBodyStep, h]
    split
    · exact regexpText_ne_none src origin pos
    · grind
  | some stop =>
    have he : stop = pos + 1 := (matchBytes_bounds h).1
    simp [regexpBodyStep, h, he]

def regexpBody (src : Source) (origin pos : Nat) : Except Diagnostic Nat :=
  regexpRun src (regexpBodyStep src origin) (regexpBodyStep_progress src origin) pos

theorem regexpBody_ok {src : Source} {origin pos close : Nat} :
    regexpBody src origin pos = .ok close ↔
      RegexpSteps (regexpBodyStep src origin) pos close ∧
      matchBytes src close [47] = some (close + 1) := by
  rw [regexpBody, regexpRun_ok, regexpBodyStep_none]

end Spec.TypeScript
