import Proofs.TypeScript.Lexical.Literal
import Proofs.TypeScript.Lexical.SpaceClass
import Spec.TypeScript.Lexical.RegexpText
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.regexp

open Spec.TypeScript

@[step]
theorem raw_spec (src : Slice U8) (origin pos : Usize) :
    raw src origin pos ⦃ r =>
      specLex (·.val) r = regexpRaw (specSource src) origin.val pos.val ⦄ := by
  unfold raw regexpRaw
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (_ | s) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specLexError, utf8.specCharacter]
  split <;> simp_all [space.u32_eq_iff, lineTerminatorCodes]
  case h_1 | h_2 | h_3 | h_4 => decide +kernel
  case h_5 => exact ⟨by assumption, by assumption, by assumption, by assumption⟩

@[step]
theorem scan_regexp_escape_spec (src : Slice U8) (origin pos : Usize) :
    scan_regexp_escape src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r = regexpEscape (specSource src) origin.val pos.val ⦄ := by
  unfold scan_regexp_escape regexpEscape
  step as ⟨slash, hs⟩
  rw [← hs]
  cases slash with
  | none => simp [specLex]
  | some next =>
    simp only [Option.map_some]
    step as ⟨entry, he⟩
    rw [← he]
    cases entry <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map]

@[step]
theorem text_spec (src : Slice U8) (origin pos : Usize) :
    text src origin pos ⦃ r =>
      specLex (Option.map (·.val)) r = regexpText (specSource src) origin.val pos.val ⦄ := by
  unfold text regexpText
  step as ⟨escape, he⟩
  rw [← he]
  rcases escape with (_ | next) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  step as ⟨entry, hr⟩
  rw [← hr]
  cases entry <;> simp [specLex, Except.map]

end seedbed_typescript.scanner.regexp
