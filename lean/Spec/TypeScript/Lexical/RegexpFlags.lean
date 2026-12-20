import Spec.TypeScript.Lexical.RegexpRun
import Spec.TypeScript.Lexical.IdentifierClass
import Spec.TypeScript.Lexical.ScalarBounds

namespace Spec.TypeScript

def regexpFlagStep (src : Source) (pos : Nat) : RegexpStepResult :=
  match sourceCharacter src pos with
  | .error d => .error d
  | .eof => .ok none
  | .scalar value next => if identifierPartCode value then .ok (some next) else .ok none

theorem regexpFlagStep_progress (src : Source) : RegexpProgress src (regexpFlagStep src) := by
  intro pos next h
  unfold regexpFlagStep at h
  split at h
  · contradiction
  · cases h
  next value stop hs =>
    split at h <;> cases h
    obtain ⟨hl, hh, _⟩ := sourceCharacter_bounds hs
    exact ⟨hl, hh⟩

theorem regexpFlagStep_none {src : Source} {pos : Nat} :
    regexpFlagStep src pos = .ok none ↔
      sourceCharacter src pos = .eof ∨
      ∃ value next, sourceCharacter src pos = .scalar value next ∧ identifierPartCode value = false := by
  cases h : sourceCharacter src pos with
  | error | eof => simp [regexpFlagStep, h]
  | scalar value next => cases hc : identifierPartCode value <;> simp [regexpFlagStep, h, hc]

def regexpFlags (src : Source) (pos : Nat) : Except Diagnostic Nat :=
  regexpRun src (regexpFlagStep src) (regexpFlagStep_progress src) pos

theorem regexpFlags_bounds {src : Source} {pos stop : Nat} (hp : pos ≤ src.length)
    (h : regexpFlags src pos = .ok stop) : pos ≤ stop ∧ stop ≤ src.length :=
  regexpRun_bounds hp h

end Spec.TypeScript
