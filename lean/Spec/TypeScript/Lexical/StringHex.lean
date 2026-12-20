import Spec.TypeScript.Lexical.HexValue
import Spec.TypeScript.Lexical.ShortHex
import Spec.TypeScript.Lexical.StringUnit
import Spec.TypeScript.Token

namespace Spec.TypeScript

abbrev StringUnitResult := Except Diagnostic (Option StringUnit)

def fixedHex (src : Source) (start width : Nat) (kind : StringUnitKind) : StringUnitResult :=
  match hexDigits src start 0 width with
  | none => .error ⟨.unicodeOutOfRange, start⟩
  | some run =>
    if run.next - start = width then .ok (some ⟨some run.value, run.next, kind⟩)
    else .error ⟨.hexDigitExpected, run.next⟩

def hexEscape (src : Source) (pos : Nat) : StringUnitResult :=
  match matchBytes src pos [92, 120] with
  | some start => fixedHex src start 2 .hex
  | none => .ok none

def bracedHex (src : Source) (first : Nat) : StringUnitResult :=
  match hexDigits src first 0 src.length with
  | none => .error ⟨.unicodeOutOfRange, first⟩
  | some run =>
    if first < run.next then
      match matchBytes src run.next [125] with
      | some stop => .ok (some ⟨some run.value, stop, .braced⟩)
      | none =>
        let kind := if run.next = src.length then DiagnosticKind.unexpectedEndOfText
          else DiagnosticKind.unterminatedUnicodeEscape
        .error ⟨kind, run.next⟩
    else .error ⟨.hexDigitExpected, run.next⟩

def stringUnicodeEscape (src : Source) (pos : Nat) : StringUnitResult :=
  match matchBytes src pos [92, 117] with
  | none => .ok none
  | some start =>
    match matchBytes src start [123] with
    | none => fixedHex src start 4 .fixed
    | some first => bracedHex src first

variable {src : Source} {pos : Nat} {u : StringUnit}

theorem hexEscape_none :
    hexEscape src pos = .ok none ↔ matchBytes src pos [92, 120] = none := by
  unfold hexEscape fixedHex
  grind

theorem stringUnicodeEscape_none :
    stringUnicodeEscape src pos = .ok none ↔ matchBytes src pos [92, 117] = none := by
  unfold stringUnicodeEscape fixedHex bracedHex
  grind

theorem hexEscape_some : hexEscape src pos = .ok (some u) ↔
    ∃ start run, matchBytes src pos [92, 120] = some start ∧
      hexDigits src start 0 2 = some run ∧ run.next = start + 2 ∧
      u = ⟨some run.value, run.next, .hex⟩ := by
  unfold hexEscape
  cases hs : matchBytes src pos [92, 120] with
  | none => simp
  | some start =>
    unfold fixedHex
    cases hd : hexDigits src start 0 2 with
    | none => simp [hd]
    | some run => simp [hd]; split <;> grind

theorem hexEscape_valid (h : hexEscape src pos = .ok (some u)) :
    u.ValidAt src.length pos ∧ u.next = pos + 4 := by
  obtain ⟨start, run, hs, hd, hn, rfl⟩ := hexEscape_some.mp h
  obtain ⟨he, hb⟩ := matchBytes_bounds hs
  obtain ⟨_, hi, hv⟩ := hexDigits_bounds (hb (by decide)) (Nat.zero_le _) hd
  have hw : run.next = pos + 4 := by rw [hn, he]; rfl
  exact ⟨StringUnit.valid_some (hw.symm ▸ Nat.lt_add_of_pos_right (by decide)) hi (by decide) hv, hw⟩

theorem fixedHex_error {start width : Nat} {kind : StringUnitKind} {d : Diagnostic}
    (hw : width ≤ 4) :
    fixedHex src start width kind = .error d ↔
      ∃ run, hexDigits src start 0 width = some run ∧ run.next < start + width ∧
        src[run.next]?.bind hexDigit = none ∧ d = ⟨.hexDigitExpected, run.next⟩ := by
  obtain ⟨run, he, _⟩ := hexDigits_short (src := src) (start := start) hw
  obtain ⟨ds, _, _, _, hn, hl, hs⟩ := hexDigits_value he
  rw [fixedHex, he]
  simp only [Option.some.injEq, exists_eq_left', hn, Nat.add_sub_cancel_left]
  split
  next h => simp [h]
  next h =>
    have hm := hs.resolve_left h
    rw [hn] at hm
    simp [hm, Nat.lt_of_le_of_ne hl h, eq_comm]

theorem bracedHex_error {first : Nat} {d : Diagnostic} :
    bracedHex src first = .error d ↔
      (hexDigits src first 0 src.length = none ∧ d = ⟨.unicodeOutOfRange, first⟩) ∨
      ∃ run, hexDigits src first 0 src.length = some run ∧
        ((first = run.next ∧ d = ⟨.hexDigitExpected, first⟩) ∨
        (first < run.next ∧ matchBytes src run.next [125] = none ∧
          d = ⟨if run.next = src.length then .unexpectedEndOfText
               else .unterminatedUnicodeEscape, run.next⟩)) := by
  unfold bracedHex
  cases hd : hexDigits src first 0 src.length with
  | none => simp [eq_comm]
  | some run =>
    obtain ⟨ds, _, _, _, hn, _, _⟩ := hexDigits_value hd
    simp only [Option.some.injEq, exists_eq_left']
    have hl : first ≤ run.next := hn.symm ▸ Nat.le_add_right _ _
    rcases Nat.eq_or_lt_of_le hl with he | ht
    · simp [← he, eq_comm]
    · cases hc : matchBytes src run.next [125] <;> simp [ht, Nat.ne_of_lt ht, eq_comm]

end Spec.TypeScript
