import Spec.TypeScript.Lexical.RegexpRun
import Spec.TypeScript.Lexical.Space
import Spec.TypeScript.Lexical.ScalarBounds

namespace Spec.TypeScript

def regexpRaw (src : Source) (origin pos : Nat) : Except Diagnostic Nat :=
  match sourceCharacter src pos with
  | .error d => .error d
  | .eof => .error ⟨.unterminatedRegex, origin⟩
  | .scalar value next =>
    if value ∈ lineTerminatorCodes.map Prod.snd then .error ⟨.unterminatedRegex, origin⟩
    else .ok next

def regexpEscape (src : Source) (origin pos : Nat) : RegexpStepResult :=
  match matchBytes src pos [92] with
  | none => .ok none
  | some next => (regexpRaw src origin next).map some

def regexpText (src : Source) (origin pos : Nat) : RegexpStepResult :=
  match regexpEscape src origin pos with
  | .ok none => (regexpRaw src origin pos).map some
  | result => result

theorem regexpRaw_progress {src : Source} {origin pos next : Nat}
    (h : regexpRaw src origin pos = .ok next) : pos < next ∧ next ≤ src.length := by
  unfold regexpRaw at h
  split at h <;> try contradiction
  next value stop hs =>
    split at h
    · contradiction
    cases h
    obtain ⟨hl, hh, _⟩ := sourceCharacter_bounds hs
    exact ⟨hl, hh⟩

private theorem raw_some {src : Source} {origin pos next : Nat}
    (h : (regexpRaw src origin pos).map some = .ok (some next)) :
    pos < next ∧ next ≤ src.length := by
  cases he : regexpRaw src origin pos <;> rw [he] at h <;> cases h
  exact regexpRaw_progress he

theorem regexpEscape_progress (src : Source) (origin : Nat) :
    RegexpProgress src (regexpEscape src origin) := by
  intro pos next h
  unfold regexpEscape at h
  split at h
  · cases h
  next start hs =>
    have hp : pos < start := by rw [(matchBytes_bounds hs).1]; exact Nat.lt_succ_self _
    obtain ⟨hl, hh⟩ := raw_some h
    exact ⟨Nat.lt_trans hp hl, hh⟩

theorem regexpText_progress (src : Source) (origin : Nat) :
    RegexpProgress src (regexpText src origin) := by
  intro pos next h
  unfold regexpText at h
  split at h
  · exact raw_some h
  · exact regexpEscape_progress src origin h

theorem regexpText_ne_none (src : Source) (origin pos : Nat) :
    regexpText src origin pos ≠ .ok none := by
  unfold regexpText
  split
  · cases regexpRaw src origin pos <;> simp [Except.map]
  · grind

end Spec.TypeScript
