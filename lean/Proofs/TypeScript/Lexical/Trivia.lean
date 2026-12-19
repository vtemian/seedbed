import Proofs.TypeScript.Lexical.Predicates
import Proofs.TypeScript.View
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.trivia

open Spec.TypeScript

theorem scan_run_loop_spec (pos : Usize) (src : Slice U8) (run : Run) :
    scan_run_loop pos src run ⦃ r =>
      r.val = runEnd (runP run) (specSource src) pos.val ⦄ := by
  unfold scan_run_loop
  step as ⟨x, hx⟩
  cases x with
  | none =>
    rw [runEnd_eof hx.symm]
    simp
  | some s =>
    have hs : readByte (specSource src) pos.val = some (specByteStep s) := hx.symm
    obtain ⟨hl, hh⟩ := readByte_progress hs
    step with keep_spec src pos s run hs as ⟨b, hb⟩
    rw [runEnd_step hs]
    simp only [specByteStep, ← hb]
    split
    · exact scan_run_loop_spec s.next src run
    · simp
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

@[step]
theorem scan_run_spec (src : Slice U8) (pos : Usize) (run : Run) :
    scan_run src pos run ⦃ r =>
      r.val = runEnd (runP run) (specSource src) pos.val ⦄ :=
  scan_run_loop_spec pos src run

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
theorem comment_spec (src : Slice U8) (pos : Usize) :
    comment src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Spec.TypeScript.comment (specSource src) pos.val ⦄ := by
  unfold comment Spec.TypeScript.comment
  step as ⟨line, hl⟩
  rw [← hl]
  cases line with
  | some body =>
    step as ⟨stop, hs⟩
    step as ⟨t, ht⟩
    simp [specLex, ht, specTriviaKind, hs, runP]
  | none =>
    step as ⟨block, hb⟩
    rw [← hb]
    cases block with
    | none => simp [specLex]
    | some body => exact block_comment_spec src pos body

@[step]
theorem scan_trivia_spec (src : Slice U8) (pos : Usize) :
    scan_trivia src pos ⦃ r =>
      specLex (Option.map specTrivia) r = Initial.triviaStep (specSource src) pos.val ⦄ := by
  unfold scan_trivia Initial.triviaStep
  step as ⟨line, hl⟩
  rw [← hl]
  cases line with
  | some stop =>
    step as ⟨t, ht⟩
    simp [specLex, ht, specTriviaKind]
  | none =>
    step as ⟨stop, hs⟩
    simp only [runP] at hs
    simp only [Option.map_none, ← hs]
    split
    · step as ⟨t, ht⟩
      simp [specLex, ht, specTriviaKind, show pos.val < stop.val by scalar_tac]
    · rw [ite_eq_right (show ¬ pos.val < stop.val by scalar_tac)]
      exact comment_spec src pos

end seedbed_typescript.scanner.trivia
