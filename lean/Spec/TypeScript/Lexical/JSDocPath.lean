import Spec.TypeScript.Lexical.IdentifierUnit
import Spec.TypeScript.Lexical.ScalarBounds

namespace Spec.TypeScript

inductive PathName where
  | outside | literal | escaped
  deriving DecidableEq, Repr

def PathName.unit (state : PathName) (src : Source) (pos : Nat) : UnitResult :=
  match state with
  | .outside => identifierStart src pos
  | .literal | .escaped => identifierPart src pos

def PathName.extend (state : PathName) (u : IdentifierUnit) : PathName :=
  if state = .escaped ∨ u.escape.isSome then .escaped else .literal

def jsdocPathStop (value : Nat) : Bool :=
  value == 44 || value == 125 || value == 9 || value == 11 || value == 12 || value == 32

def jsdocPathStep (src : Source) (pos : Nat) (state : PathName) :
    Except Diagnostic (Option (Nat × PathName)) :=
  match state.unit src pos with
  | .error d => .error d
  | .ok (some u) => .ok (some (u.next, state.extend u))
  | .ok none =>
    match sourceCharacter src pos with
    | .error d => .error d
    | .eof => .ok none
    | .scalar value next =>
      if jsdocPathStop value then .ok none
      else .ok (some (next, if state = .literal ∧ value = 45 then .literal else .outside))

variable {src : Source} {pos next stop : Nat} {state after : PathName} {d : Diagnostic}

theorem PathName.unit_valid {u : IdentifierUnit} (h : state.unit src pos = .ok (some u)) :
    pos < u.next ∧ u.next ≤ src.length := by
  let accept := if state = .outside then identifierStartCode else identifierPartCode
  have he : identifierUnit accept src pos = .ok (some u) := by
    cases state <;> exact h
  obtain ⟨_, hu⟩ := identifierUnit_some.mp he
  cases hesc : u.escape with
  | none =>
    rw [hesc] at hu
    obtain ⟨hl, hh, _⟩ := sourceCharacter_bounds hu.2
    exact ⟨hl, hh⟩
  | some form =>
    rw [hesc] at hu
    obtain ⟨hl, hh, _⟩ := unicodeEscape_bounds hu
    exact ⟨hl, hh⟩

theorem jsdocPathStep_valid (h : jsdocPathStep src pos state = .ok (some (next, after))) :
    pos < next ∧ next ≤ src.length := by
  unfold jsdocPathStep at h
  split at h
  · contradiction
  next u he =>
    cases h
    exact PathName.unit_valid he
  · split at h
    · contradiction
    · contradiction
    next value q hs =>
      split at h
      · contradiction
      · cases h
        obtain ⟨hl, hh, _⟩ := sourceCharacter_bounds hs
        exact ⟨hl, hh⟩

def jsdocPathRun (src : Source) (pos : Nat) (state : PathName) : Except Diagnostic Nat :=
  match _h : jsdocPathStep src pos state with
  | .error d => .error d
  | .ok none => .ok pos
  | .ok (some (next, s)) => jsdocPathRun src next s
termination_by src.length - pos
decreasing_by
  obtain ⟨hl, hh⟩ := jsdocPathStep_valid _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

inductive PathSteps (src : Source) : Nat → PathName → Nat → PathName → Prop
  | nil {p s} : PathSteps src p s p s
  | cons {p s q t r u} : jsdocPathStep src p s = .ok (some (q, t)) →
      PathSteps src q t r u → PathSteps src p s r u

theorem PathSteps.bounds (h : PathSteps src pos state stop after) (hp : pos ≤ src.length) :
    pos ≤ stop ∧ stop ≤ src.length := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, hp⟩
  | cons he _ ih =>
    obtain ⟨hl, hh⟩ := jsdocPathStep_valid he
    exact ⟨Nat.le_trans (Nat.le_of_lt hl) (ih hh).1, (ih hh).2⟩

theorem jsdocPathRun_ok :
    jsdocPathRun src pos state = .ok stop ↔
      ∃ s, PathSteps src pos state stop s ∧ jsdocPathStep src stop s = .ok none := by
  constructor
  · fun_induction jsdocPathRun src pos state
    case case1 => intro h; contradiction
    case case2 p s he => intro h; cases h; exact ⟨s, .nil, he⟩
    case case3 p s q t he ih =>
      intro h
      obtain ⟨u, hs, hu⟩ := ih h
      exact ⟨u, .cons he hs, hu⟩
  · rintro ⟨s, hs, he⟩
    induction hs with
    | nil => rw [jsdocPathRun, he]
    | cons h _ ih => rw [jsdocPathRun, h]; exact ih he

theorem jsdocPathRun_error :
    jsdocPathRun src pos state = .error d ↔
      ∃ last s, PathSteps src pos state last s ∧ jsdocPathStep src last s = .error d := by
  constructor
  · fun_induction jsdocPathRun src pos state
    case case1 p s e he => intro h; cases h; exact ⟨p, s, .nil, he⟩
    case case2 => intro h; contradiction
    case case3 p s q t he ih =>
      intro h
      obtain ⟨r, u, hs, hu⟩ := ih h
      exact ⟨r, u, .cons he hs, hu⟩
  · rintro ⟨last, s, hs, he⟩
    induction hs with
    | nil => rw [jsdocPathRun, he]
    | cons h _ ih => rw [jsdocPathRun, h]; exact ih he

theorem jsdocPathRun_valid (hp : pos ≤ src.length) (h : jsdocPathRun src pos state = .ok stop) :
    pos ≤ stop ∧ stop ≤ src.length ∧
      (sourceCharacter src stop = .eof ∨
       ∃ v q, sourceCharacter src stop = .scalar v q ∧ v ∈ [44, 125, 9, 11, 12, 32]) := by
  obtain ⟨s, hs, he⟩ := jsdocPathRun_ok.mp h
  refine ⟨(hs.bounds hp).1, (hs.bounds hp).2, ?_⟩
  unfold jsdocPathStep at he
  split at he <;> try contradiction
  split at he
  · contradiction
  next hf => exact .inl hf
  next v q hv =>
    split at he
    next hm => exact .inr ⟨v, q, hv, by simpa [jsdocPathStop, or_assoc] using hm⟩
    · contradiction

end Spec.TypeScript
