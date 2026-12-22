import Proofs.TypeScript.Lexical.JSDocPath
import Proofs.TypeScript.Lexical.JsxText
import Proofs.TypeScript.Lexical.Leading
import Proofs.TypeScript.Lexical.LineBreak
import Proofs.TypeScript.Lexical.Symbol
import Proofs.TypeScript.Lexical.NameToken
import Proofs.TypeScript.Lexical.NumericLiteral
import Proofs.TypeScript.Lexical.StringLiteral
import Proofs.TypeScript.Lexical.TemplateToken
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
theorem number_lead_spec (src : Slice U8) (first : source.ByteStep) :
    number_lead src first ⦃ r => r = Initial.numberLead (specSource src) (specByteStep first) ⦄ := by
  unfold number_lead Initial.numberLead
  simp only [u8_eq_iff, specByteStep]
  split
  next h =>
    have hd : Initial.digit 46 = false := rfl
    step as ⟨byte, hb⟩
    rw [← List.head?_drop]
    cases byte with
    | none => simp [digits.read_empty hb.symm, h, hd]
    | some s =>
      have hs : readByte (specSource src) first.next.val = some (specByteStep s) := hb.symm
      rw [(digits.read_step hs).1]
      simpa [h, hd] using run.digit_spec s.value
  next h =>
    have he : (first.value.val == 46) = false := by simp_all
    simpa [he] using run.digit_spec first.value

@[step]
theorem number_lexeme_spec (src : Slice U8) (pos : Usize) :
    number_lexeme src pos ⦃ r =>
      specLex specLexeme r = Initial.numberLexeme (specSource src) pos.val ⦄ := by
  unfold number_lexeme Initial.numberLexeme
  step as ⟨hit, hh⟩
  rw [← hh]
  rcases hit with (_ | n) | err <;>
    simp [specLex, specLexeme, specTokenKind, specLexError, number.specNumber]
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
      step as ⟨isTemplate, ht⟩
      rw [← ht]
      split
      · have hc : (first.value.val == 125) = decide (first.value = 125#u8) := by
          apply Bool.eq_iff_iff.mpr
          simp [u8_eq_iff]
        rw [hc]
        apply template_lexeme_spec
      step as ⟨d, hd⟩
      erw [← hd]
      split
      all_goals
        step as ⟨pair, hp⟩
        erw [← hp]
        rcases pair with ⟨⟨kind, stop⟩⟩ | e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          specLex, specFlagged, specLexeme, specFlags, TokenFlags.plain, Except.map]

@[step]
theorem jsx_child_lexeme_spec (src : Slice U8) (pos : Usize) :
    jsx_child_lexeme src pos ⦃ r => specLex specFlagged r =
      Initial.jsxChildLexeme (specSource src) pos.val ⦄ := by
  unfold jsx_child_lexeme Initial.jsxChildLexeme
  step as ⟨hit, hh⟩
  rw [← hh]
  cases hit with
  | some pair =>
    obtain ⟨kind, stop⟩ := pair
    simp [specLex, specFlagged, specFlags, specLexeme, TokenFlags.plain]
  | none =>
    step as ⟨entry, he⟩
    rw [← he]
    rcases entry with (_ | t) | err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, specFlagged, specTokenKind, specFlags, TokenFlags.plain, jsx.specText, specSpan]
    split <;> simp_all

namespace jsdoc

@[step]
theorem ordinary_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    ordinary src pos mode ⦃ r => specLex specFlagged r =
      Initial.jsdocPathOrdinary (specSource src) pos.val (specMode mode) ⦄ := by
  unfold ordinary Initial.jsdocPathOrdinary
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ⟨items, start⟩ | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, trivia.specLeading]
  exact lexeme_spec src start .Normal mode

@[step]
theorem first_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    first src pos mode ⦃ r => specLex specFlagged r =
      Initial.jsdocPathFirst (specSource src) pos.val (specMode mode) ⦄ := by
  unfold first Initial.jsdocPathFirst
  step as ⟨entry, he⟩
  rw [← he]
  rcases entry with ⟨items, start⟩ | err <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      specLex, trivia.specLeading]
  step as ⟨result, hr⟩
  simp only [specGoal] at hr
  rw [← hr]
  cases result with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  | Ok pair =>
    obtain ⟨kind, stop, flags⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specLex, specFlagged]
    apply WP.spec_bind (Pₘ := fun b => b = (specTokenKind kind == .star))
    · cases kind <;> rfl
    rintro _ rfl
    cases hs : (specTokenKind kind == .star)
    · simp [specLex, specFlagged]
    · simp only [ite_true, Bool.true_and]
      step as ⟨hasBreak, hb⟩
      simp only [specToken, Token.precedingLineBreak] at hb
      rw [← hb]
      cases hasBreak
      · simp [specLex, specFlagged]
      · simp only [ite_true]
        exact ordinary_spec src stop mode

@[step]
theorem path_end_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    path_end src pos mode ⦃ r => specLex (fun q => q.val) r =
      Initial.jsdocPathEnd (specSource src) pos.val (specMode mode) ⦄ := by
  unfold path_end Initial.jsdocPathEnd
  step as ⟨entry, he⟩
  rw [← he]
  cases entry with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  | Ok pair =>
    obtain ⟨kind, stop, flags⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specLex, specFlagged]
    apply WP.spec_bind (Pₘ := fun b => b =
      (specTokenKind kind == .comma || specTokenKind kind == .rightBrace || specTokenKind kind == .eof))
    · cases kind <;> rfl
    rintro _ rfl
    split
    · rfl
    · exact path_run_spec src stop .Outside

@[step]
theorem namepath_lexeme_spec (src : Slice U8) (start : Usize) (mode : token.Mode) :
    namepath_lexeme src start mode ⦃ r => specLex specFlagged r =
      Initial.jsdocNamepathLexeme (specSource src) start.val (specMode mode) ⦄ := by
  unfold namepath_lexeme Initial.jsdocNamepathLexeme
  step as ⟨entry, he⟩
  simp only [specGoal] at he
  rw [← he]
  cases entry with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, specLex]
  | Ok pair =>
    obtain ⟨kind, stop, flags⟩ := pair
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, specLex, specFlagged]
    apply WP.spec_bind (Pₘ := fun b => b = (specTokenKind kind == .kwModule))
    · cases kind <;> rfl
    rintro _ rfl
    simp only [beq_iff_eq]
    split
    · step as ⟨last, hl⟩
      rw [← hl]
      cases last <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        specLex, specFlagged, specTokenKind]
    · rfl

end jsdoc

@[step]
theorem goal_lexeme_spec (src : Slice U8) (pos start : Usize) (goal : token.Goal) (mode : token.Mode) :
    goal_lexeme src pos start goal mode ⦃ r => specLex specFlagged r =
      Initial.goalLexeme (specSource src) pos.val start.val (specGoal goal) (specMode mode) ⦄ := by
  unfold goal_lexeme Initial.goalLexeme
  cases goal <;> simp [specGoal, UScalar.eq_equiv]
  case JsxChild => exact jsx_child_lexeme_spec src start
  case JsdocNamepath => exact jsdoc.namepath_lexeme_spec src start mode
  case JsxAttribute =>
    split
    · step as ⟨entry, he⟩
      rw [← he]
      rcases entry with (_ | s) | err <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          specLex, specFlagged, specTokenKind, specFlags, TokenFlags.plain, specSpan]
      exact lexeme_spec src start .JsxAttribute mode
    · exact lexeme_spec src start .JsxAttribute mode
  all_goals apply lexeme_spec

@[step]
theorem scan_goal_leading_spec (src : Slice U8) (pos : Usize) (goal : token.Goal) :
    scan_goal_leading src pos goal ⦃ r => specLex trivia.specLeading r =
      Initial.scanLeading (specSource src) pos.val (specGoal goal) ⦄ := by
  unfold scan_goal_leading Initial.scanLeading
  cases goal <;> simp [specGoal]
  case JsxChild => rfl
  all_goals exact trivia.scan_leading_spec src pos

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
