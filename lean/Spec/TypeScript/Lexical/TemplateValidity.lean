import Spec.TypeScript.Lexical.TemplateAscii
import Spec.TypeScript.Lexical.TemplateEscape

namespace Spec.TypeScript

variable {src : Source} {pos stop : Nat} {tagged : Bool} {u : TemplateUnit}

private theorem templateHexEnd_ascii (src : Source) (pos : Nat) :
    AsciiRange src pos (templateHexEnd src pos) := by
  unfold templateHexEnd
  cases h : readByte src pos with
  | none => rw [runEnd_eof h]; exact .refl _ _
  | some step =>
    rw [runEnd_step h]
    split
    next hd =>
      exact (readByte_ascii h (hexDigit_ascii hd)).trans (templateHexEnd_ascii src step.next)
    · exact .refl _ _
termination_by src.length - pos
decreasing_by
  obtain ⟨hl, hh⟩ := readByte_progress h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

private theorem after_hex {start : Nat} (hl : pos < start) (hh : start ≤ src.length)
    (ha : AsciiRange src pos start) :
    pos < templateHexEnd src start ∧ templateHexEnd src start ≤ src.length ∧
    AsciiRange src pos (templateHexEnd src start) :=
  ⟨Nat.lt_of_lt_of_le hl (runEnd_bounds hh).1, (runEnd_bounds hh).2,
    ha.trans (templateHexEnd_ascii src start)⟩

theorem invalidTemplateEnd_valid (h : invalidTemplateEnd src pos = some stop) :
    pos < stop ∧ stop ≤ src.length ∧ AsciiRange src pos stop := by
  unfold invalidTemplateEnd at h
  split at h
  next e he =>
    cases h
    obtain ⟨hl, hh⟩ := legacyEscape_progress he
    exact ⟨hl, hh, legacyEscape_ascii he⟩
  split at h
  next start hs =>
    cases h
    exact after_hex (by rw [(matchBytes_bounds hs).1]; simp) ((matchBytes_bounds hs).2 (by decide))
      (matchBytes_ascii hs (by decide))
  obtain ⟨start, hs, h⟩ := Option.bind_eq_some_iff.mp h
  have hp : pos < start := by rw [(matchBytes_bounds hs).1]; simp
  have ha := matchBytes_ascii hs (by decide)
  split at h
  · cases h; exact after_hex hp ((matchBytes_bounds hs).2 (by decide)) ha
  next first hf =>
    cases h
    have hl : start < first := by rw [(matchBytes_bounds hf).1]; simp
    obtain ⟨lo, hi, ascii⟩ := after_hex (Nat.lt_trans hp hl) ((matchBytes_bounds hf).2 (by decide))
      (ha.trans (matchBytes_ascii hf (by decide)))
    simp only [templateBracedEnd]
    cases hc : matchBytes src (templateHexEnd src first) [125] with
    | none => exact ⟨lo, hi, ascii⟩
    | some last =>
      have he : templateHexEnd src first < last := by rw [(matchBytes_bounds hc).1]; simp
      exact ⟨Nat.lt_trans lo he, (matchBytes_bounds hc).2 (by decide),
        ascii.trans (matchBytes_ascii hc (by decide))⟩

def TemplateUnit.ValidAt (src : Source) (pos : Nat) (u : TemplateUnit) : Prop :=
  pos < u.next ∧ u.next ≤ src.length ∧ ∀ b ∈ u.units src, b < 0x10000

theorem templateEscape_none :
    templateEscape src pos tagged = .ok none ↔ matchBytes src pos [92] = none := by
  rw [← escapeSequence_none]
  unfold templateEscape
  cases escapeSequence src pos with
  | ok opt => cases opt <;> simp
  | error err => cases tagged <;> cases invalidTemplateEnd src pos <;> simp

theorem templateEscape_decoded {ch : StringUnit} :
    templateEscape src pos tagged = .ok (some (.decoded ch)) ↔ escapeSequence src pos = .ok (some ch) := by
  unfold templateEscape
  cases escapeSequence src pos with
  | ok opt => cases opt <;> simp
  | error err => cases tagged <;> cases invalidTemplateEnd src pos <;> simp

theorem templateEscape_invalid {span : Span} {d : Diagnostic} :
    templateEscape src pos tagged = .ok (some (.invalid span d)) ↔
      tagged = true ∧ escapeSequence src pos = .error d ∧ span.start = pos ∧
      invalidTemplateEnd src pos = some span.stop := by
  obtain ⟨start, last⟩ := span
  unfold templateEscape
  cases escapeSequence src pos with
  | ok opt => cases opt <;> simp
  | error err => cases tagged <;> cases invalidTemplateEnd src pos <;> simp <;> grind

theorem templateEscape_valid (h : templateEscape src pos tagged = .ok (some u)) :
    u.ValidAt src pos := by
  unfold templateEscape at h
  split at h
  next opt he =>
    cases opt with
    | none => cases h
    | some ch =>
      cases h
      have hv := escapeSequence_valid he
      exact ⟨hv.1, hv.2.1, fun _ => hv.units_lt⟩
  split at h
  · split at h
    next last hl =>
      cases h
      obtain ⟨lo, hi, ha⟩ := invalidTemplateEnd_valid hl
      exact ⟨lo, hi, fun _ hb => Nat.lt_trans (ha.bytes hb) (by decide)⟩
    · contradiction
  · contradiction

end Spec.TypeScript
