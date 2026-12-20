import Spec.TypeScript.Lexical.IdentifierName

namespace Spec.TypeScript

def decodeNameUnit (src : Source) (pos : Nat) : Option IdentifierUnit := do
  let .scalar value next := sourceCharacter src pos | none
  if value = 92 then
    let e ← unicodeEscape src pos
    return ⟨e.value, e.next, some e.form⟩
  else return ⟨value, next, none⟩

def replayUnit (src : Source) (pos stop : Nat) : Option IdentifierUnit :=
  if pos < stop then do
    let u ← decodeNameUnit src pos
    if u.next ≤ stop then some u else none
  else none

private theorem decodeNameUnit_some {src : Source} {pos : Nat} {u : IdentifierUnit} :
    decodeNameUnit src pos = some u ↔
      match u.escape with
      | none => u.value ≠ 92 ∧ sourceCharacter src pos = .scalar u.value u.next
      | some form => unicodeEscape src pos = some ⟨u.value, u.next, form⟩ := by
  constructor
  · intro h
    unfold decodeNameUnit at h
    split at h
    next value next hs =>
      split at h
      · obtain ⟨e, he, hu⟩ := Option.bind_eq_some_iff.mp h
        cases hu
        exact he
      next hv =>
        cases h
        exact ⟨hv, hs⟩
    · contradiction
  · obtain ⟨value, next, form⟩ := u
    cases form with
    | none =>
      rintro ⟨hne, hs⟩
      simp [decodeNameUnit, hs, hne]
    | some form =>
      intro h
      obtain ⟨head, hh, he⟩ := Option.bind_eq_some_iff.mp h
      simp [decodeNameUnit, escapeHead_slash hh, unicodeEscape, hh, he]

theorem replayUnit_some {src : Source} {pos stop : Nat} {u : IdentifierUnit} :
    replayUnit src pos stop = some u ↔ pos < stop ∧ u.next ≤ stop ∧
      match u.escape with
      | none => u.value ≠ 92 ∧ sourceCharacter src pos = .scalar u.value u.next
      | some form => unicodeEscape src pos = some ⟨u.value, u.next, form⟩ := by
  rw [← decodeNameUnit_some]
  unfold replayUnit
  split
  next h =>
    simp only [h, true_and]
    constructor
    · intro he
      obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp he
      split at he
      next hb =>
        cases he
        exact ⟨hb, ha⟩
      · contradiction
    · rintro ⟨hb, ha⟩
      exact Option.bind_eq_some_iff.mpr ⟨u, ha, ite_eq_left hb⟩
  next h => simp [h]

inductive Spells (src : Source) : Nat → Nat → List IdentifierUnit → Prop
  | nil {p} : Spells src p p []
  | cons {p stop u us} : replayUnit src p stop = some u → p < u.next →
      Spells src u.next stop us → Spells src p stop (u :: us)

theorem Spells.le {src : Source} {p stop : Nat} {us : List IdentifierUnit}
    (h : Spells src p stop us) : p ≤ stop := by
  cases h with
  | nil => exact Nat.le_refl _
  | cons hr _ _ => exact Nat.le_of_lt (replayUnit_some.mp hr).1

theorem Spells.unique {src : Source} {p stop : Nat} {us vs : List IdentifierUnit}
    (h : Spells src p stop us) (other : Spells src p stop vs) : us = vs := by
  induction h generalizing vs with
  | nil =>
    cases other with
    | nil => rfl
    | cons hr _ _ => exact (Nat.lt_irrefl _ (replayUnit_some.mp hr).1).elim
  | cons hr _ _ ih =>
    cases other with
    | nil => exact (Nat.lt_irrefl _ (replayUnit_some.mp hr).1).elim
    | cons hs _ rest =>
      cases Option.some.inj (hr.symm.trans hs)
      rw [ih rest]

def replayName (src : Source) (pos stop : Nat) : Option (List Nat) :=
  if _hlt : pos < stop then
    match replayUnit src pos stop with
    | none => none
    | some u =>
      if _hp : pos < u.next then (replayName src u.next stop).map (u.value :: ·)
      else none
  else if pos = stop then some [] else none
termination_by stop - pos
decreasing_by exact Nat.sub_lt_sub_left _hlt _hp

theorem Spells.replayName {src : Source} {pos stop : Nat} {us : List IdentifierUnit}
    (h : Spells src pos stop us) : replayName src pos stop = some (us.map IdentifierUnit.value) := by
  induction h with
  | nil =>
    rw [Spec.TypeScript.replayName]
    simp
  | cons hr hp _ ih =>
    rw [Spec.TypeScript.replayName, dite_eq_left (replayUnit_some.mp hr).1]
    simp [hr, hp, ih]

end Spec.TypeScript
