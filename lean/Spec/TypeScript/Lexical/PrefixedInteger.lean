import Spec.TypeScript.Lexical.RequiredDigits

namespace Spec.TypeScript

def radixMarker : Nat → Option Radix
  | 66 | 98 => some .binary
  | 79 | 111 => some .octal
  | 88 | 120 => some .hex
  | _ => none

def integerPrefix (src : Source) (pos : Nat) : Option (Radix × Nat) := do
  let first ← readByte src pos
  if first.value ≠ 48 then none else
    let marker ← readByte src first.next
    if marker.next < src.length then
      let radix ← radixMarker marker.value
      return (radix, marker.next)
    else none

def prefixedInteger (src : Source) (pos : Nat) (radix : Radix) :
    Except Diagnostic (Option DigitRun) :=
  match integerPrefix src pos with
  | none => .ok none
  | some (actual, start) =>
    if actual = radix then (requiredDigits src start radix).map some else .ok none

def binaryInteger (src : Source) (pos : Nat) := prefixedInteger src pos .binary

def octalInteger (src : Source) (pos : Nat) := prefixedInteger src pos .octal

def hexInteger (src : Source) (pos : Nat) := prefixedInteger src pos .hex

variable {src : Source} {pos start : Nat} {radix : Radix} {run : DigitRun}

theorem integerPrefix_iff : integerPrefix src pos = some (radix, start) ↔
    src[pos]? = some 48 ∧ src[pos + 1]?.bind radixMarker = some radix ∧
      start = pos + 2 ∧ start < src.length := by
  constructor
  · intro h
    obtain ⟨first, hfirst, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hfirst
    split at h
    · contradiction
    next hzero =>
      have hz : b = 48 := Decidable.byContradiction hzero
      subst b
      obtain ⟨marker, hmarker, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hmarker
      split at h
      next ht =>
        obtain ⟨_, hr, he⟩ := Option.bind_eq_some_iff.mp h
        cases he
        exact ⟨hb, Option.bind_eq_some_iff.mpr ⟨m, hm, hr⟩, rfl, ht⟩
      · contradiction
  · rintro ⟨hb, hh, rfl, ht⟩
    obtain ⟨m, hm, hr⟩ := Option.bind_eq_some_iff.mp hh
    simp [integerPrefix, readByte, hb, hm, hr, ht]

private theorem prefixedInteger_eq :
    prefixedInteger src pos radix = if integerPrefix src pos = some (radix, pos + 2)
      then (requiredDigits src (pos + 2) radix).map some else .ok none := by
  unfold prefixedInteger
  split
  · simp_all
  next actual start hp =>
    have hs := (integerPrefix_iff.mp hp).2.2.1
    subst start
    simp [hp]

theorem prefixedInteger_iff : prefixedInteger src pos radix = .ok (some run) ↔
    integerPrefix src pos = some (radix, pos + 2) ∧
      digits src (pos + 2) radix = .ok (some run) := by
  rw [← requiredDigits_iff, prefixedInteger_eq]
  split
  next hp => cases requiredDigits src (pos + 2) radix <;> simp [Except.map, hp]
  · simp_all

theorem prefixedInteger_error {e : Diagnostic} :
    prefixedInteger src pos radix = .error e ↔
      integerPrefix src pos = some (radix, pos + 2) ∧
        ((DigitBoundary radix (src.drop (pos + 2)) ∧ e = ⟨radix.expected, pos + 2⟩) ∨
          digits src (pos + 2) radix = .error e) := by
  rw [← requiredDigits_error, prefixedInteger_eq]
  split
  next hp => cases requiredDigits src (pos + 2) radix <;> simp [Except.map, hp]
  · simp_all

theorem prefixedInteger_progress (h : prefixedInteger src pos radix = .ok (some run)) :
    pos < run.stop ∧ run.stop ≤ src.length := by
  obtain ⟨hp, hl⟩ := digits_progress (prefixedInteger_iff.mp h).2
  exact ⟨Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hp, hl⟩

end Spec.TypeScript
