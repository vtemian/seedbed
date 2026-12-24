import Spec.TypeScript.Lexical.Escape
import Spec.TypeScript.Lexical.IdentifierClass
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

structure IdentifierUnit where
  value : Nat
  next : Nat
  escape : Option EscapeForm
  deriving DecidableEq, Repr

abbrev UnitResult := Except Diagnostic (Option IdentifierUnit)

def escapedUnit (accept : Nat → Bool) (src : Source) (pos : Nat) : UnitResult :=
  match escapeHead src pos with
  | none => .ok none
  | some head =>
    if accept head.2.value then
      match finishEscape src head with
      | some e => .ok (some ⟨e.value, e.next, some e.form⟩)
      | none =>
        let stop := head.2.next
        let kind := if stop = src.length then DiagnosticKind.unexpectedEndOfText
          else DiagnosticKind.unterminatedUnicodeEscape
        .error ⟨kind, stop⟩
    else .ok none

def identifierUnit (accept : Nat → Bool) (src : Source) (pos : Nat) : UnitResult :=
  match sourceCharacter src pos with
  | .error d => .error d
  | .eof => .ok none
  | .scalar value next =>
    if value = 92 then escapedUnit accept src pos
    else if accept value then .ok (some ⟨value, next, none⟩)
    else .ok none

def identifierStart := identifierUnit identifierStartCode

def identifierPart := identifierUnit identifierPartCode

theorem escapeHead_slash {src : Source} {pos : Nat} {head : EscapeForm × HexRun}
    (h : escapeHead src pos = some head) : sourceCharacter src pos = .scalar 92 (pos + 1) := by
  obtain ⟨_, hs, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨step, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨byte, he, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp he
  split at hs
  next hv =>
    change src[pos] = 92 at hv
    rw [sourceCharacter, ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hp)), ite_eq_right (Nat.ne_of_lt hp),
      utf8Sequence, List.drop_eq_getElem_cons hp, hv]
    rfl
  · contradiction

theorem finishEscape_value {src : Source} {head : EscapeForm × HexRun} {e : UnicodeEscape}
    (h : finishEscape src head = some e) : e.value = head.2.value := by
  obtain ⟨form, digits⟩ := head
  cases form with
  | fixed =>
    cases h
    rfl
  | braced =>
    obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    rfl

theorem identifierUnit_some {accept : Nat → Bool} {src : Source} {pos : Nat} {u : IdentifierUnit} :
    identifierUnit accept src pos = .ok (some u) ↔
      accept u.value = true ∧
      match u.escape with
      | none => u.value ≠ 92 ∧ sourceCharacter src pos = .scalar u.value u.next
      | some form => unicodeEscape src pos = some ⟨u.value, u.next, form⟩ := by
  constructor
  · intro h
    unfold identifierUnit at h
    split at h
    · cases h
    · cases h
    next value next hs =>
      split at h
      · unfold escapedUnit at h
        split at h
        · cases h
        next head hh =>
          split at h
          next ha =>
            split at h
            next e he =>
              cases h
              exact ⟨by simpa only [finishEscape_value he] using ha,
                Option.bind_eq_some_iff.mpr ⟨head, hh, he⟩⟩
            · cases h
          · cases h
      next hn =>
        split at h
        next ha =>
          cases h
          exact ⟨ha, hn, hs⟩
        · cases h
  · obtain ⟨value, next, escape⟩ := u
    rintro ⟨ha, h⟩
    cases escape with
    | none =>
      obtain ⟨hn, hs⟩ := h
      simp [identifierUnit, hs, hn, ha]
    | some form =>
      obtain ⟨head, hh, he⟩ := Option.bind_eq_some_iff.mp h
      have hv : value = head.2.value := finishEscape_value he
      have heq : accept head.2.value = true := hv ▸ ha
      simp [identifierUnit, escapeHead_slash hh, escapedUnit, hh, heq, he]

end Spec.TypeScript
