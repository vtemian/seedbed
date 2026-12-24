import Spec.TypeScript.Lexical.StringHex

namespace Spec.TypeScript

def UnicodeEscape.stringUnit (e : UnicodeEscape) : StringUnit :=
  let kind := match e.form with
    | .fixed => StringUnitKind.fixed
    | .braced => StringUnitKind.braced
  ⟨some e.value, e.next, kind⟩

variable {src : Source} {pos : Nat} {u : StringUnit}

theorem stringUnicodeEscape_iff :
    stringUnicodeEscape src pos = .ok (some u) ↔
      ∃ e, unicodeEscape src pos = some e ∧ u = e.stringUnit := by
  unfold stringUnicodeEscape unicodeEscape escapeHead
  cases matchBytes src pos [92, 117] with
  | none => simp
  | some start =>
    cases hb : matchBytes src start [123] with
    | none =>
      cases hd : hexDigits src start 0 4 with
      | none => simp [hb, fixedHex, hd]
      | some run =>
        by_cases hw : run.next - start = 4 <;>
          simp [hb, fixedHex, hd, hw, finishEscape, UnicodeEscape.stringUnit, eq_comm]
    | some first =>
      cases hd : hexDigits src first 0 src.length with
      | none => simp [hb, bracedHex, hd]
      | some run =>
        by_cases hn : first < run.next
        · cases hc : matchBytes src run.next [125] <;>
            simp [hb, bracedHex, hd, hn, finishEscape, hc, UnicodeEscape.stringUnit, eq_comm]
        · simp [hb, bracedHex, hd, hn]

theorem stringUnicodeEscape_valid (h : stringUnicodeEscape src pos = .ok (some u)) :
    u.ValidAt src.length pos := by
  obtain ⟨e, he, rfl⟩ := stringUnicodeEscape_iff.mp h
  obtain ⟨lo, hi, hv⟩ := unicodeEscape_bounds he
  exact StringUnit.valid_some lo hi (by cases e.form <;> decide) hv

end Spec.TypeScript
