import Proofs.TypeScript.Lexical.StringEscape
import Spec.TypeScript.Lexical.StringCharacter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

def specQuote : StringQuote → Spec.TypeScript.StringQuote
  | .Single => .single
  | .Double => .double

@[step]
theorem StringQuote.byte_spec (quote : StringQuote) :
    quote.byte ⦃ r => r.val = (specQuote quote).byte ⦄ := by
  cases quote <;> simp [StringQuote.byte, specQuote, Spec.TypeScript.StringQuote.byte]

@[step]
theorem raw_string_character_spec (src : Slice U8) (pos : Usize) :
    raw_string_character src pos ⦃ r =>
      specLex (Option.map string_escape.specUnit) r =
        Spec.TypeScript.rawStringCharacter (specSource src) pos.val ⦄ := by
  unfold raw_string_character Spec.TypeScript.rawStringCharacter
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with (_ | s) | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, specLexError, utf8.specCharacter]
  split <;> simp_all [space.u32_eq_iff, string_escape.specUnit, string_escape.specKind]
  case h_1 | h_2 => decide +kernel
  case h_3 => constructor <;> assumption

@[step]
theorem scan_string_character_spec (src : Slice U8) (pos : Usize) (quote : StringQuote) :
    scan_string_character src pos quote ⦃ r =>
      specLex (Option.map string_escape.specUnit) r =
        Spec.TypeScript.stringCharacter (specSource src) pos.val (specQuote quote) ⦄ := by
  unfold scan_string_character Spec.TypeScript.stringCharacter
  step as ⟨byte, hb⟩
  step as ⟨delimiter, hd⟩
  rw [← hb, ← hd]
  cases delimiter with
  | some stop => simp [specLex]
  | none =>
    simp
    step as ⟨unit, hu⟩
    rw [← hu]
    rcases unit with (_ | u) | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
    exact raw_string_character_spec src pos

end seedbed_typescript.scanner.string
