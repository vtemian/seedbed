import Proofs.TypeScript.Lexical.SpaceClass
import Proofs.TypeScript.Lexical.StringUnit
import Spec.TypeScript.Lexical.StringEscape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string_escape

open Spec.TypeScript

@[step]
theorem simple_escape_spec (value : U32) :
    simple_escape value ⦃ r => r.map (·.val) = simpleEscape value.val ⦄ := by
  unfold simple_escape
  split <;> try (simp only [WP.spec_ok]; decide +kernel)
  unfold simpleEscape
  split <;> simp_all [space.u32_eq_iff] <;> contradiction

@[step]
theorem escaped_character_spec (src : Slice U8) (start : Usize) :
    escaped_character src start ⦃ r =>
      specLex (Option.map specUnit) r = escapedCharacter (specSource src) start.val ⦄ := by
  unfold escaped_character escapedCharacter
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, utf8.specCharacter]
  | Ok opt =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    cases opt with
    | none => simp [specLex, specLexError, utf8.specCharacter]
    | some s =>
      simp [utf8.specCharacter]
      step as ⟨code, hc⟩
      rw [← hc]
      cases code <;> simp [specLex, specUnit, specKind]

end seedbed_typescript.scanner.string_escape
