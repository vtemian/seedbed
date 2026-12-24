import Proofs.TypeScript.Lexical.DecimalTail
import Proofs.TypeScript.Lexical.LegacyInteger
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.decimal

open Spec.TypeScript

@[step]
theorem dot_fraction_spec (src : Slice U8) (pos : Usize) :
    dot_fraction src pos ⦃ r =>
      specLex (Option.map specBody) r = dotFraction (specSource src) pos.val ⦄ := by
  unfold dot_fraction dotFraction
  step as ⟨dot, hd⟩
  cases dot with
  | none => simp [← hd, specLex]
  | some start =>
    simp [← hd]
    step as ⟨first, hf⟩
    rw [← List.head?_drop]
    cases first with
    | none => simp [digits.read_empty hf.symm, specLex]
    | some s =>
      have hs : readByte (specSource src) start.val = some (specByteStep s) := hf.symm
      rw [(digits.read_step hs).1]
      step as ⟨accept, ha⟩
      simp only [digits.specRadix] at ha
      simp only [List.head?_cons, Option.any_some, ← ha]
      split
      · step as ⟨part, hp⟩
        simp only [digits.specRadix] at hp
        cases part <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, ← hp]
        step as ⟨body, hb⟩
        cases body <;> simp [specLex, Except.map, ← hb]
      · simp [specLex]

@[step]
theorem legacy_error_spec (src : Slice U8) (pos : Usize) (legacy : LegacyInteger) :
    legacy_error src pos legacy ⦃ r =>
      specLexError r = legacyError (specSource src) pos.val (specLegacy legacy) ⦄ := by
  unfold legacy_error legacyError specLegacy
  dsimp only
  split
  · simp [specLexError]
  · step as ⟨body, hb⟩
    simp only [digits.specRun] at hb
    rw [← hb]
    cases body <;> simp [specLex, specLexError]

@[step]
theorem decimal_body_spec (src : Slice U8) (pos : Usize) :
    decimal_body src pos ⦃ r =>
      specLex (Option.map specBody) r = decimalBody (specSource src) pos.val ⦄ := by
  unfold decimal_body decimalBody
  step as ⟨legacy, hl⟩
  rw [← hl]
  cases legacy with
  | some value =>
    step as ⟨err, he⟩
    simp [specLex, he]
  | none =>
    step as ⟨part, hp⟩
    rcases part with (_ | whole) | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex, ← hp]
    · exact dot_fraction_spec src pos
    · step as ⟨body, hb⟩
      cases body <;> simp [specLex, Except.map, ← hb]

end seedbed_typescript.scanner.decimal
