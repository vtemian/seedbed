import Proofs.TypeScript.Lexical.Leading
import Proofs.TypeScript.Lexical.Symbol
import Proofs.TypeScript.Lexical.NameToken
import Proofs.TypeScript.Lexical.NumericLiteral
import Proofs.TypeScript.Lexical.StringLiteral
import Spec.TypeScript.Lexical.Trace
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner

open Spec.TypeScript

@[step]
theorem name_lead_spec (byte : U8) :
    name_lead byte ⦃ r => r = Initial.nameLead byte.val ⦄ := by
  unfold name_lead Initial.nameLead
  step as ⟨b, hb⟩
  rw [← hb]
  cases b
  · simp [u8_eq_iff]
    split <;> simp_all
    split <;> simp_all
  · simp

@[step]
theorem string_lead_spec (byte : U8) :
    string_lead byte ⦃ r => r = Initial.stringLead byte.val ⦄ := by
  unfold string_lead Initial.stringLead
  split <;> simp_all [u8_eq_iff]
  exact Bool.eq_iff_iff.mpr (by simp_all)

@[step]
theorem string_lexeme_spec (src : Slice U8) (pos : Usize) :
    string_lexeme src pos ⦃ r =>
      specLex specFlagged r = Initial.stringLexeme (specSource src) pos.val ⦄ := by
  unfold string_lexeme Initial.stringLexeme
  step with string.read_string_spec src pos as ⟨entry, he⟩
  cases hs : stringLiteral (specSource src) pos.val with
  | error d =>
    rw [hs] at he
    cases entry <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, Except.map] at he ⊢
    exact he
  | ok opt =>
    rw [hs] at he
    cases entry with
    | Err => simp [specLex, Except.map] at he
    | Ok out =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases out <;> cases opt <;> simp [specLex, Except.map, specLexError] at he ⊢
      rename_i actual s
      have hstop : actual.span.stop.val = s.span.stop :=
        congrArg (fun t : string.Summary => t.1.stop) he
      have hf : actual.flags.fixed = s.flags.fixed :=
        congrArg (fun t : string.Summary => t.2.2.fixed) he
      have hb : actual.flags.braced = s.flags.braced :=
        congrArg (fun t : string.Summary => t.2.2.braced) he
      simp [specFlagged, specTokenKind, specFlags, hstop, hf, hb]

@[step]
theorem number_lead_spec (byte : U8) :
    number_lead byte ⦃ r => r = Initial.numberLead byte.val ⦄ := by
  unfold number_lead Initial.numberLead
  step as ⟨d, hd⟩
  cases d <;> simp [← hd, u8_eq_iff]
  exact Bool.eq_iff_iff.mpr (by simp)

@[step]
theorem number_or_dot_spec (src : Slice U8) (pos next : Usize) :
    number_or_dot src pos next ⦃ r =>
      specLex specLexeme r = Initial.numberOrDot (specSource src) pos.val next.val ⦄ := by
  unfold number_or_dot Initial.numberOrDot
  step as ⟨hit, hh⟩
  rw [← hh]
  rcases hit with (_ | n) | err <;>
    simp [specLex, specLexeme, specTokenKind, number.specNumber]
  split <;> simp_all

@[step]
theorem lexeme_spec (src : Slice U8) (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    lexeme src pos goal mode ⦃ r =>
      specLex specFlagged r = Initial.lexeme (specSource src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  unfold lexeme Initial.lexeme
  step as ⟨byte, hb⟩
  rw [← hb]
  cases byte with
  | none => simp [specLex, specFlagged, specTokenKind, specFlags, TokenFlags.plain]
  | some first =>
    step as ⟨isName, hn⟩
    simp only [Option.map_some, specByteStep, ← hn]
    split
    · cases goal <;> simp only [Std.bind_ok] <;> apply name_lexeme_spec
    · step as ⟨isString, hs⟩
      rw [← hs]
      split
      · exact string_lexeme_spec src pos
      step as ⟨d, hd⟩
      rw [← hd]
      split
      all_goals
        step as ⟨pair, hp⟩
        erw [← hp]
        rcases pair with ⟨⟨kind, stop⟩⟩ | e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          specLex, specFlagged, specLexeme, specFlags, TokenFlags.plain, Except.map]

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
        obtain ⟨kind, stop, flags⟩ := pair
        simp [specScan, specLex, specFlagged, specToken, specSpan]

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
