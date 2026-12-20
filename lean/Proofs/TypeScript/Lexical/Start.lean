import Proofs.TypeScript.Lexical.Predicates
import Proofs.TypeScript.Lexical.ScanSpace
import Proofs.TypeScript.View
import Spec.TypeScript.Lexical.Start
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.trivia

open Spec.TypeScript seedbed_typescript.scanner.run

private theorem matchBytes_append (src : Source) (pos : Nat) (xs ys : Source) :
    matchBytes src pos (xs ++ ys) =
      (matchBytes src pos xs).bind fun mid => matchBytes src mid ys := by
  induction xs generalizing pos with
  | nil => simp [matchBytes]
  | cons x xs ih =>
    cases h : readByte src pos with
    | none => simp [matchBytes, h]
    | some s => by_cases hx : s.value = x <;> simp [matchBytes, h, hx, ih]

@[step]
theorem bom_end_spec (src : Slice U8) (pos : Usize) :
    bom_end src pos ⦃ r => r.map (·.val) = matchBytes (specSource src) pos.val [239, 187, 191] ⦄ := by
  unfold bom_end
  step as ⟨pair, hp⟩
  rw [show [239, 187, 191] = [239, 187] ++ [191] from rfl, matchBytes_append, ← hp]
  cases pair with
  | none => simp
  | some mid =>
    step as ⟨last, hl⟩
    simp only [Option.map_some, Option.bind_some, matchBytes, ← hl]
    cases last <;> simp [specByteStep, u8_eq_iff]
    split <;> simp_all

@[step]
theorem scan_source_start_spec (src : Slice U8) (pos : Usize) :
    scan_source_start src pos ⦃ r =>
      specLex (Option.map specTrivia) r = sourceStart (specSource src) pos.val ⦄ := by
  unfold scan_source_start sourceStart
  step as ⟨pair, hp⟩
  rw [← hp]
  have hz : pos = 0#usize ↔ pos.val = 0 :=
    ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  cases pair <;> simp only [Option.map_some, Option.map_none, bne_iff_ne, hz, ite_not]
  · split
    · step as ⟨mark, hm⟩
      rw [← hm]
      cases mark with
      | none => simp [specLex]
      | some stop =>
        step as ⟨last, hs⟩
        step as ⟨t, ht⟩
        simp [specLex, ht, specTriviaKind, hs, spaceCursor_eq]
    · simp [specLex]
  · split
    · step as ⟨stop, hs⟩
      step as ⟨t, ht⟩
      simp [specLex, ht, specTriviaKind, hs, runP]
    · simp [specLex, specLexError]

end seedbed_typescript.scanner.trivia
