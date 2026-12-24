import Proofs.TypeScript.Lexical.ScanConflict
import Proofs.TypeScript.Lexical.Start
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.trivia

open Spec.TypeScript
open seedbed_typescript.scanner.run

@[step]
theorem block_comment_spec (src : Slice U8) (pos body : Usize) :
    block_comment src pos body ⦃ r =>
      specLex (Option.map specTrivia) r = blockComment (specSource src) pos.val body.val ⦄ := by
  unfold block_comment blockComment
  step as ⟨first, hf⟩
  step as ⟨close, hc⟩
  step as ⟨ending, he⟩
  simp only [runP] at hf hc
  rw [← hf, ← hc, ← he]
  cases ending with
  | none => simp [specLex, specLexError]
  | some stop =>
    step as ⟨t, ht⟩
    simp [specLex, ht, specTriviaKind]

@[step]
theorem scan_single_line_comment_spec (src : Slice U8) (pos : Usize) :
    scan_single_line_comment src pos ⦃ r =>
      r.map specTrivia = singleLineComment (specSource src) pos.val ⦄ := by
  unfold scan_single_line_comment singleLineComment
  step as ⟨line, hl⟩
  rw [← hl]
  cases line with
  | none => simp
  | some body =>
    step as ⟨stop, hs⟩
    step as ⟨t, ht⟩
    simp [ht, specTriviaKind, hs, runP]

@[step]
theorem scan_multi_line_comment_spec (src : Slice U8) (pos : Usize) :
    scan_multi_line_comment src pos ⦃ r =>
      specLex (Option.map specTrivia) r = multiLineComment (specSource src) pos.val ⦄ := by
  unfold scan_multi_line_comment multiLineComment
  step as ⟨block, hb⟩
  rw [← hb]
  cases block with
  | none => simp [specLex]
  | some body => exact block_comment_spec src pos body

@[step]
theorem comment_spec (src : Slice U8) (pos : Usize) :
    comment src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Spec.TypeScript.comment (specSource src) pos.val ⦄ := by
  unfold comment Spec.TypeScript.comment
  step as ⟨line, hl⟩
  rw [← hl]
  cases line with
  | some t => simp [specLex]
  | none => exact scan_multi_line_comment_spec src pos

@[step]
theorem ordinary_trivia_spec (src : Slice U8) (pos : Usize) :
    ordinary_trivia src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Initial.ordinaryTrivia (specSource src) pos.val ⦄ := by
  unfold ordinary_trivia Initial.ordinaryTrivia
  step as ⟨marker, hm⟩
  rw [← hm]
  cases marker
  case some => simp [specLex, specLexError]
  simp
  step as ⟨line, hl⟩
  rw [← hl]
  cases line with
  | some stop =>
    step as ⟨t, ht⟩
    simp [specLex, ht, specTriviaKind]
  | none =>
    step as ⟨stop, hs⟩
    simp only [Option.map_none, spaceCursor_eq, ← hs]
    split
    · step as ⟨t, ht⟩
      simp [specLex, ht, specTriviaKind]
    · exact comment_spec src pos

@[step]
theorem scan_trivia_spec (src : Slice U8) (pos : Usize) :
    scan_trivia src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Initial.triviaStep (specSource src) pos.val ⦄ := by
  unfold scan_trivia Initial.triviaStep
  step as ⟨start, hs⟩
  rw [← hs]
  rcases start with ((_ | t) | e) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  exact ordinary_trivia_spec src pos

end seedbed_typescript.scanner.trivia
