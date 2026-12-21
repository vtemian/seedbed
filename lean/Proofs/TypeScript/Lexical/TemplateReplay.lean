import Proofs.TypeScript.Lexical.TemplateStep
import Proofs.TypeScript.Lexical.Utf16
import Spec.TypeScript.Lexical.TemplateReplay
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

def valueUnits (src : Source) : TemplateValue → List Nat
  | .Decoded u => string.specUnits u.units
  | .Raw s => (specSpan s).bytes src

def valueNext : TemplateValue → Usize
  | .Decoded u => u.next
  | .Raw s => s.stop

def valueRaw : TemplateValue → Option Span
  | .Decoded _ => none
  | .Raw s => some (specSpan s)

def unitRaw : Spec.TypeScript.TemplateUnit → Option Span
  | .decoded _ => none
  | .invalid s _ => some s

def specValue (src : Source) (v : TemplateValue) : List Nat × Nat × Option Span :=
  (valueUnits src v, (valueNext v).val, valueRaw v)

def viewUnit (src : Source) (u : Spec.TypeScript.TemplateUnit) : List Nat × Nat × Option Span :=
  (u.units src, u.next, unitRaw u)

@[step]
theorem replay_template_unit_spec (src : Slice U8) (pos stop : Usize) :
    replay_template_unit src pos stop ⦃ r => r.map (specValue (specSource src)) =
      (replayTemplateUnit (specSource src) pos.val stop.val).map (viewUnit (specSource src)) ⦄ := by
  unfold replay_template_unit replayTemplateUnit
  split
  · rw [ite_eq_right (show ¬ pos.val < stop.val by scalar_tac)]
    simp
  · rw [ite_eq_left (show pos.val < stop.val by scalar_tac)]
    step as ⟨entry, he⟩
    rw [← he]
    rcases entry with (⟨delim, last⟩ | unit) | err <;> simp [specLex, specStep]
    cases unit with
    | Invalid span issue =>
      simp only [specUnit, Spec.TypeScript.TemplateUnit.next, specSpan]
      split
      · simp [show ¬ span.stop.val ≤ stop.val by scalar_tac]
      · simp [show span.stop.val ≤ stop.val by scalar_tac, specValue, valueUnits, valueNext,
          valueRaw, viewUnit, Spec.TypeScript.TemplateUnit.units, Spec.TypeScript.TemplateUnit.next,
          unitRaw, specSpan]
    | Decoded u =>
      simp only [specUnit, Spec.TypeScript.TemplateUnit.next, string_escape.specUnit]
      split
      · simp [show ¬ u.next.val ≤ stop.val by scalar_tac]
      · have hb : u.next.val ≤ stop.val := by scalar_tac
        cases hv : u.value with
        | none =>
          simp [hb, specValue, valueUnits, valueNext, valueRaw, viewUnit, unitRaw,
            Spec.TypeScript.TemplateUnit.units, Spec.TypeScript.TemplateUnit.next, StringUnit.units,
            string.specUnits]
        | some value =>
          step as ⟨units, hu⟩
          simp [hb, specValue, valueUnits, valueNext, valueRaw, viewUnit, unitRaw,
            Spec.TypeScript.TemplateUnit.units, Spec.TypeScript.TemplateUnit.next, StringUnit.units, hu]

theorem replay_template_unit_bounds (src : Slice U8) (pos stop : Usize) :
    replay_template_unit src pos stop ⦃ r => ∀ v, r = some v →
      pos.val < (valueNext v).val ∧ (valueNext v).val ≤ stop.val ∧
      (valueNext v).val ≤ (specSource src).length ∧
      ∀ b ∈ valueUnits (specSource src) v, b < 0x10000 ⦄ := by
  apply WP.spec_mono (replay_template_unit_spec src pos stop)
  rintro _ he v rfl
  obtain ⟨u, hu, hv⟩ := Option.map_eq_some_iff.mp he.symm
  obtain ⟨hs, hb⟩ := replayTemplateUnit_some.mp hu
  obtain ⟨lo, hi, hlt⟩ := templateStep_valid hs
  obtain ⟨hun, hv⟩ := Prod.mk.inj hv
  obtain ⟨hn, _⟩ := Prod.mk.inj hv
  rw [← hn, ← hun]
  exact ⟨lo, hb, hi, hlt⟩

end seedbed_typescript.scanner.template
