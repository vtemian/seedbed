import Proofs.TypeScript.Parser.DriverArrowProbe
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.DelimitedArrowRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

def StageFailure (actual : dispatch.StageError) (why : Initial.Failure) : Prop :=
  match actual with
  | .Pending target => why = .pending (rule.decode target)
  | .Parse .Miss => why = .miss
  | .Parse .Exhausted => why = .exhausted
  | .Parse (.Lexical e) => why = .lexical (specLexError e)
  | .Parse (.SyntaxError offset) => why = .syntaxError offset.val
  | .Parse .TooLarge => False

theorem StageFailure.done {src : Slice U8} {depth : Nat} {s : full.Parser}
    {e : dispatch.StageError} {why : Initial.Failure} (agree : StageFailure e why)
    (h : s.log.Valid) :
    Delivers src depth (nodePost src s (.fail why)) (.Done (.Err e)) s := by
  apply Delivers.done
  refine ⟨.refl h, ?_⟩
  cases e with
  | Pending target => exact ⟨rfl, congrArg Initial.Reply.fail agree⟩
  | Parse reason =>
    cases reason
    case Miss => exact ⟨rfl, congrArg Initial.Reply.fail agree⟩
    case TooLarge => exact False.elim agree
    all_goals exact congrArg Initial.Reply.fail agree

theorem StageFailure.miss_iff {e : dispatch.StageError} {why : Initial.Failure}
    (agree : StageFailure e why) : e = .Parse .Miss ↔ why = .miss := by
  cases e with
  | Pending => simp only [StageFailure] at agree; simp [agree]
  | Parse reason =>
    cases reason
    case TooLarge => exact False.elim agree
    all_goals simp only [StageFailure] at agree; simp [agree]

namespace delimited_arrow

theorem head_spec (src : Slice U8) (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync generic : Bool)
    (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    head src mode q isAsync generic ⦃ e => StageFailure e
      (Full.delimitedHeadIssue (specSource src) ctx q.pos.val q.depth.val isAsync generic) ⦄ := by
  unfold head Full.delimitedHeadIssue
  split
  next zero =>
    rw [WP.spec_ok, ite_eq_left (show q.depth.val = 0 by scalar_tac)]
    rfl
  next positive =>
    rw [ite_eq_right (show q.depth.val ≠ 0 by scalar_tac)]
    cases isAsync
    case false =>
      cases generic <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl
    simp only [↓reduceIte]
    apply WP.spec_bind (scanner.scan_correct src q.pos .Normal mode)
    intro item hs
    simp only [specGoal, ← hm] at hs
    rw [← hs]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      rfl
    | Ok kw =>
      simp only [hc, type_word.invalid_escape_eq, Std.bind_ok, specScan]
      cases (!ctx.flags.typeProbe && ((specToken kw).flags.fixed || (specToken kw).flags.braced))
      case true =>
        rw [WP.spec_ok]
        rfl
      cases generic <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] <;> rfl

theorem speculate_spec {e : dispatch.StageError} {why : Initial.Failure}
    (agree : StageFailure e why) :
    speculate e ⦃ result => StageFailure result why.speculate ⦄ := by
  unfold speculate
  cases e with
  | Pending =>
    simp only [StageFailure] at agree
    rw [agree, WP.spec_ok]
    rfl
  | Parse reason =>
    cases reason
    case TooLarge => exact False.elim agree
    all_goals
      simp only [StageFailure] at agree
      rw [agree, WP.spec_ok]
      rfl

theorem issue_spec (src : Slice U8) (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync generic : Bool)
    (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    issue src mode q isAsync generic ⦃ e => StageFailure e
      (Full.delimitedIssue (specSource src) ctx q.pos.val q.depth.val isAsync generic) ⦄ := by
  unfold issue Full.delimitedIssue
  apply WP.spec_bind (arrow_probe.decide_spec src mode q ctx isAsync generic hm hc)
  intro result post
  cases result with
  | Err err =>
    cases err <;> simp only [arrow_probe.DecisionPost] at post
    all_goals first | contradiction | (rw [post, WP.spec_ok]; rfl)
  | Ok decision =>
    simp only [arrow_probe.DecisionPost] at post
    rw [post]
    cases decision with
    | Declined =>
      rw [WP.spec_ok]
      rfl
    | Possible =>
      apply WP.spec_bind (head_spec src mode q ctx isAsync generic hm hc)
      exact fun _ agree => speculate_spec agree
    | Definite => exact head_spec src mode q ctx isAsync generic hm hc

end delimited_arrow
end seedbed_typescript.parser.driver
