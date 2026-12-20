import Proofs.TypeScript.Lexical.Token
import Proofs.TypeScript.Lexical.Predicates
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

@[step]
theorem match_byte_spec (src : Slice U8) (pos : Usize) (byte : U8) :
    match_byte src pos byte ⦃ r =>
      r.map (·.val) = matchBytes (specSource src) pos.val [byte.val] ⦄ := by
  unfold match_byte
  step as ⟨x, hx⟩
  rw [matchBytes, ← hx]
  cases x <;> simp [specByteStep, u8_eq_iff, matchBytes]
  split <;> simp

@[step]
theorem simple_regex_spec (src : Slice U8) (pos body : Usize) :
    simple_regex src pos body ⦃ r =>
      specLex specLexeme r = Initial.simpleRegex (specSource src) pos.val body.val ⦄ := by
  unfold simple_regex Initial.simpleRegex
  step as ⟨stop, hs⟩
  step as ⟨last, hl⟩
  simp only [run.runP] at hs
  simp only [← hs, ← hl]
  cases last with
  | none => simp [specLex, specLexError]
  | some byte =>
    simp [specByteStep, u8_eq_iff]
    split
    · step as ⟨flags, hf⟩
      simp [specLex, specLexeme, specTokenKind, hf, run.runP]
    · split_ifs <;> simp_all [specLex, specLexError]

end seedbed_typescript.scanner
