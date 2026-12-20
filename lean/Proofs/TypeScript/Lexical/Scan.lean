import Proofs.TypeScript.Lexical.Leading
import Proofs.TypeScript.Lexical.Symbol
import Proofs.TypeScript.Lexical.Word
import Spec.TypeScript.Lexical.Trace
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

@[step]
theorem lexeme_spec (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    lexeme src pos goal mode ⦃ r =>
      specLex specLexeme r = Initial.lexeme (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  unfold lexeme Initial.lexeme
  step as ⟨byte, hb⟩
  rw [← hb]
  cases byte with
  | none => simp [specLex, specLexeme, specTokenKind]
  | some first =>
    have hfirst : readByte (specSource src) pos.val = some (specByteStep first) := hb.symm
    step as ⟨isName, hn⟩
    simp only [Option.map_some, specByteStep, ← hn]
    split
    · obtain ⟨hl, hh⟩ := readByte_progress hfirst
      change pos.val < first.next.val at hl
      change first.next.val ≤ (specSource src).length at hh
      cases goal
      all_goals
        step as ⟨stop, hs⟩
        have hbounds : first.next.val ≤ stop.val ∧ stop.val ≤ (specSource src).length := by
          rw [hs]
          exact runEnd_bounds hh
        have h1 := Nat.le_trans (Nat.le_of_lt hl) hbounds.1
        have h2 : stop.val ≤ src.length := by simpa [specSource] using hbounds.2
        step with word_kind_spec src pos stop h1 h2 as ⟨kind, hk⟩
        simp +ground [specLex, specLexeme, hk, hs, run.runP, specGoal]
    · step as ⟨d, hd⟩
      rw [← hd]
      split
      · exact decimal_integer_spec src pos first
      · exact symbol_spec src pos first goal mode

@[step]
theorem scan_correct (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan src pos goal mode ⦃ r =>
      specScan r = Initial.scan (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  unfold scan Initial.scan
  have hlen : (specSource src).length = src.length := by simp [specSource]
  rw [hlen]
  dsimp only
  split
  next hp =>
    rw [ite_eq_left (show src.length < pos.val by scalar_tac)]
    simp [specScan, specLexError]
  next hp =>
    rw [ite_eq_right (show ¬ src.length < pos.val by scalar_tac)]
    step as ⟨items, hi⟩
    rw [← hi]
    cases items with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specScan, specLex]
    | Ok value =>
      obtain ⟨leading, start⟩ := value
      simp only [core.result.Result.Insts.CoreOpsTry.branch, specLex, trivia.specLeading]
      step as ⟨result, hr⟩
      rw [← hr]
      cases result with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specScan, specLex]
      | Ok pair =>
        obtain ⟨kind, stop⟩ := pair
        simp [specScan, specLex, specLexeme, specToken, specSpan, specFlags, TokenFlags.plain]

theorem scan_valid (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan src pos goal mode ⦃ r => ∀ t, r = .Ok t →
      Token.ValidAt src.length pos.val (specToken t) ∧ t.goal = goal ∧
        (t.kind ≠ .Eof → pos.val < t.span.stop.val) ⦄ := by
  apply WP.spec_mono (scan_correct src pos goal mode)
  intro r hr t he
  subst r
  have ht : Initial.scan (specSource src) pos.val (specGoal goal) (specMode mode) =
    .ok (specToken t) := hr.symm
  obtain ⟨hv, hg, hp⟩ := Initial.scan_valid ht
  refine ⟨by simpa [specSource] using hv, ?_, ?_⟩
  · change specGoal t.goal = specGoal goal at hg
    revert hg
    cases t.goal <;> cases goal <;> simp [specGoal]
  · intro hn
    apply hp
    change specTokenKind t.kind ≠ .eof
    revert hn
    cases t.kind <;> simp [specTokenKind]

end seedbed_typescript.scanner
