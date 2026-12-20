import Proofs.TypeScript.Lexical.Literal
import Proofs.TypeScript.Lexical.PunctuatorContext
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

@[step]
theorem symbol_spec (src : Slice U8) (pos : Usize) (first : source.ByteStep)
    (goal : token.Goal) (mode : token.Mode) :
    symbol src pos first goal mode ⦃ r =>
      specLex specLexeme r = Initial.symbol (specSource src) pos.val (specByteStep first)
        (specGoal goal) (specMode mode) ⦄ := by
  unfold symbol Initial.symbol
  simp [u8_eq_iff, specByteStep]
  split <;> rename_i hs <;> simp [hs]
  case' isTrue =>
    cases goal <;> simp [specGoal]
    case Regex => exact simple_regex_spec src pos first.next
  all_goals
    step as ⟨hit, hh⟩
    simp [specByteStep, *] at hh
    erw [← hh]
    cases hit <;> simp [specLex, specLexError]

end seedbed_typescript.scanner
