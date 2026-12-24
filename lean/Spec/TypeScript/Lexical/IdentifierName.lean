import Spec.TypeScript.Lexical.IdentifierUnit

namespace Spec.TypeScript

structure IdentifierName where
  span : Span
  units : List IdentifierUnit
  deriving DecidableEq, Repr

def IdentifierName.value (name : IdentifierName) : List Nat :=
  name.units.map IdentifierUnit.value

def IdentifierName.fixed (name : IdentifierName) : Bool :=
  name.units.any (fun u => u.escape == some .fixed)

def IdentifierName.braced (name : IdentifierName) : Bool :=
  name.units.any (fun u => u.escape == some .braced)

def IdentifierName.prepend (name : IdentifierName) (pos : Nat) (u : IdentifierUnit) :
    IdentifierName :=
  ⟨⟨pos, name.span.stop⟩, u :: name.units⟩

def identifierContinuation (src : Source) (pos : Nat) (jsx : Bool) : UnitResult :=
  match if jsx then matchBytes src pos [45] else none with
  | some stop => .ok (some ⟨45, stop, none⟩)
  | none => identifierPart src pos

def nameRun (src : Source) (jsx : Bool) (pos : Nat) (first : IdentifierUnit) :
    Except Diagnostic IdentifierName :=
  if _h : pos < first.next ∧ first.next ≤ src.length then
    match identifierContinuation src first.next jsx with
    | .error d => .error d
    | .ok none => .ok ⟨⟨pos, first.next⟩, [first]⟩
    | .ok (some u) =>
      match nameRun src jsx first.next u with
      | .error d => .error d
      | .ok rest => .ok (rest.prepend pos first)
  else .error ⟨.invalidPosition, pos⟩
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

abbrev NameResult := Except Diagnostic (Option IdentifierName)

def readName (src : Source) (pos : Nat) (jsx : Bool) : NameResult :=
  match identifierStart src pos with
  | .error d => .error d
  | .ok none => .ok none
  | .ok (some first) =>
    match nameRun src jsx pos first with
    | .error d => .error d
    | .ok name => .ok (some name)

def identifierName (src : Source) (pos : Nat) := readName src pos false

def jsxIdentifierName (src : Source) (pos : Nat) := readName src pos true

def privateIdentifier (src : Source) (pos : Nat) : NameResult :=
  match matchBytes src pos [35] with
  | none => .ok none
  | some start =>
    match identifierName src start with
    | .error d => .error d
    | .ok none => .error ⟨.unexpectedByte, pos⟩
    | .ok (some name) => .ok (some (name.prepend pos ⟨35, start, none⟩))

def IdentifierName.Valid (name : IdentifierName) (src : Source) (pos : Nat) (jsx : Bool) : Prop :=
  name.span.start = pos ∧ pos < name.span.stop ∧ name.span.stop ≤ src.length ∧
    name.units ≠ [] ∧ identifierContinuation src name.span.stop jsx = .ok none

theorem nameRun_valid {src : Source} {jsx : Bool} {pos : Nat} {first : IdentifierUnit}
    {name : IdentifierName} (h : nameRun src jsx pos first = .ok name) :
    name.Valid src pos jsx := by
  rw [nameRun] at h
  split at h
  next hb =>
    split at h
    · cases h
    next he =>
      cases h
      exact ⟨rfl, hb.1, hb.2, by simp, he⟩
    next u _ =>
      split at h
      · cases h
      next rest hr =>
        cases h
        obtain ⟨_, hl, hh, _, he⟩ := nameRun_valid hr
        exact ⟨rfl, Nat.lt_trans hb.1 hl, hh, by simp [IdentifierName.prepend], he⟩
  · cases h
termination_by src.length - pos
decreasing_by
  have hb : pos < first.next ∧ first.next ≤ src.length := by assumption
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hb.1 hb.2) hb.1

theorem readName_valid {src : Source} {pos : Nat} {jsx : Bool} {name : IdentifierName}
    (h : readName src pos jsx = .ok (some name)) : name.Valid src pos jsx := by
  unfold readName at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    next _ hr =>
      cases h
      exact nameRun_valid hr

theorem privateIdentifier_valid {src : Source} {pos : Nat} {name : IdentifierName}
    (h : privateIdentifier src pos = .ok (some name)) : name.Valid src pos false := by
  unfold privateIdentifier at h
  split at h
  · cases h
  next start hs =>
    split at h
    · cases h
    · cases h
    next n hn =>
      cases h
      have hw : pos < start := by rw [(matchBytes_bounds hs).1]; exact Nat.lt_succ_self _
      obtain ⟨_, hl, hh, _, he⟩ := readName_valid hn
      exact ⟨rfl, Nat.lt_trans hw hl, hh, by simp [IdentifierName.prepend], he⟩

end Spec.TypeScript
