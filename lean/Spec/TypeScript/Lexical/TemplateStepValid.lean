import Spec.TypeScript.Lexical.TemplateStep

namespace Spec.TypeScript

variable {src : Source} {pos : Nat} {tagged : Bool} {u : TemplateUnit}

private theorem raw_unit {value next : Nat} (hl : pos < next) (hh : next ≤ src.length)
    (hv : value ≤ 0x10FFFF) :
    (TemplateUnit.decoded ⟨some value, next, .raw⟩).ValidAt src pos :=
  ⟨hl, hh, fun _ => utf16_lt hv⟩

theorem rawTemplateCharacter_valid (h : rawTemplateCharacter src pos = .ok (.unit u)) :
    u.ValidAt src pos := by
  unfold rawTemplateCharacter at h
  split at h <;> try contradiction
  next v next hv =>
    obtain ⟨hl, hh, hb⟩ := sourceCharacter_bounds hv
    split at h
    · simp only at h
      cases hc : matchBytes src next [10] with
      | none =>
        rw [hc] at h
        cases h
        exact raw_unit hl hh (by decide)
      | some stop =>
        rw [hc] at h
        cases h
        have hn : next < stop := by rw [(matchBytes_bounds hc).1]; simp
        exact raw_unit (Nat.lt_trans hl hn) ((matchBytes_bounds hc).2 (by decide)) (by decide)
    · cases h; exact raw_unit hl hh hb

theorem templateStep_unit : templateStep src pos tagged = .ok (.unit u) ↔
    matchBytes src pos [96] = none ∧ matchBytes src pos [36, 123] = none ∧
    (templateEscape src pos tagged = .ok (some u) ∨
      templateEscape src pos tagged = .ok none ∧ rawTemplateCharacter src pos = .ok (.unit u)) := by
  unfold templateStep
  grind

theorem templateStep_valid (h : templateStep src pos tagged = .ok (.unit u)) :
    u.ValidAt src pos := by
  obtain ⟨_, _, he | ⟨_, hr⟩⟩ := templateStep_unit.mp h
  · exact templateEscape_valid he
  · exact rawTemplateCharacter_valid hr

example : (templateStep [96] 0 false).toOption = some (.finish .backtick 1) := by decide +kernel
example : (templateStep [36, 123] 0 true).toOption =
    some (.finish .substitution 2) := by decide +kernel
example : (templateStep [36] 0 false).toOption =
    some (.unit (.decoded ⟨some 36, 1, .raw⟩)) := by decide +kernel
example : (templateStep [92, 36, 123] 0 false).toOption =
    some (.unit (.decoded ⟨some 36, 2, .identity⟩)) := by decide +kernel
example : (templateStep [13, 10] 0 false).toOption =
    some (.unit (.decoded ⟨some 10, 2, .raw⟩)) := by decide +kernel
example : (templateStep [13, 96] 0 true).toOption =
    some (.unit (.decoded ⟨some 10, 1, .raw⟩)) := by decide +kernel
example : (templateStep [226, 128, 168] 0 true).toOption =
    some (.unit (.decoded ⟨some 8232, 3, .raw⟩)) := by decide +kernel
example : templateStep [96] 1 true = .error ⟨.unterminatedTemplate, 1⟩ := by with_unfolding_all rfl
example : templateStep [0x80] 0 false = .error ⟨.invalidUtf8, 0⟩ := by with_unfolding_all rfl
example : templateStep [] 1 true = .error ⟨.invalidPosition, 1⟩ := by with_unfolding_all rfl

end Spec.TypeScript
