import Proofs.TypeScript.Lexical.TemplateEscape
import Spec.TypeScript.Lexical.TemplateStep
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

def specDelimiter : TemplateDelimiter → Spec.TypeScript.TemplateDelimiter
  | .Backtick => .backtick
  | .Substitution => .substitution

def specStep : TemplateStep → Spec.TypeScript.TemplateStep
  | .Finish delimiter stop => .finish (specDelimiter delimiter) stop.val
  | .Unit u => .unit (specUnit u)

@[step]
theorem raw_template_character_spec (src : Slice U8) (pos : Usize) :
    raw_template_character src pos ⦃ r =>
      specLex specStep r = rawTemplateCharacter (specSource src) pos.val ⦄ := by
  unfold raw_template_character rawTemplateCharacter
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ((_ | s) | err) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specLexError, utf8.specCharacter, space.u32_eq_iff]
  split
  · step as ⟨lf, hl⟩
    rw [← hl]
    cases lf <;> simp [specStep, specUnit, string_escape.specUnit, string_escape.specKind]
  · simp [specStep, specUnit, string_escape.specUnit, string_escape.specKind]

@[step]
theorem scan_template_step_spec (src : Slice U8) (pos : Usize) (tagged : Bool) :
    scan_template_step src pos tagged ⦃ r =>
      specLex specStep r = templateStep (specSource src) pos.val tagged ⦄ := by
  unfold scan_template_step templateStep
  step as ⟨tick, ht⟩
  rw [← ht]
  cases tick <;> simp [specLex, specStep, specDelimiter]
  step as ⟨sub, hs⟩
  rw [← hs]
  cases sub <;> simp
  step as ⟨escape, he⟩
  rw [← he]
  rcases escape with ((_ | u) | err) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  exact raw_template_character_spec src pos

end seedbed_typescript.scanner.template
