import Spec.TypeScript.Lexical.TemplateStep

namespace Spec.TypeScript

variable {src : Source} {pos : Nat} {tagged : Bool}

theorem templateStep_finish {stop : Nat} {delimiter : TemplateDelimiter} :
    templateStep src pos tagged = .ok (.finish delimiter stop) ↔
      matchBytes src pos delimiter.bytes = some stop := by
  have hd : matchBytes src pos [96] = none ∨ matchBytes src pos [36, 123] = none := by
    cases h : readByte src pos <;> simp [matchBytes, h] <;> grind
  unfold templateStep rawTemplateCharacter
  cases delimiter <;> simp only [TemplateDelimiter.bytes] <;> grind

theorem templateStep_error {d : Diagnostic} :
    templateStep src pos tagged = .error d ↔
      matchBytes src pos [96] = none ∧ matchBytes src pos [36, 123] = none ∧
        (templateEscape src pos tagged = .error d ∨
         templateEscape src pos tagged = .ok none ∧
           (sourceCharacter src pos = .error d ∨
            sourceCharacter src pos = .eof ∧ d = ⟨.unterminatedTemplate, pos⟩)) := by
  unfold templateStep rawTemplateCharacter
  grind

end Spec.TypeScript
