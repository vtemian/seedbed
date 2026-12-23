import Proofs.TypeScript.Parser.DriverDelimitedIssue
import Proofs.TypeScript.Parser.DriverParenStart
import Spec.TypeScript.Full.ArrowChoices
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

private def CandidatePost (pos : Nat) (probe : Initial.Reply Full.ArrowDecision)
    (generic : Initial.Failure) : core.result.Result Bool dispatch.StageError → Prop
  | .Ok definite => probe = .hit (if definite then .definite else .possible) pos {}
  | .Err e => ∃ why, StageFailure e why ∧ ∀ selected rest,
      Full.parenSelect probe selected (Initial.choiceReply (.fail generic) rest) =
        Initial.choiceReply (.fail why) rest

private theorem candidate_spec (src : Slice U8) (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync : Bool) (hm : ctx.mode = specMode mode)
    (hc : q.context = full.project ctx) :
    candidate src mode q isAsync ⦃ r => CandidatePost q.pos.val
      (Full.arrowDecisionReply (specSource src) ctx q.pos.val isAsync false)
      (Full.delimitedIssue (specSource src) ctx q.pos.val q.depth.val isAsync true) r ⦄ := by
  have generic := delimited_arrow.issue_spec src mode q ctx isAsync true hm hc
  unfold candidate
  apply WP.spec_bind (arrow_probe.decide_spec src mode q ctx isAsync false hm hc)
  intro result post
  cases result with
  | Err err =>
    cases err <;> simp only [arrow_probe.DecisionPost] at post
    all_goals try exact False.elim post
    case Lexical e =>
      rw [post, WP.spec_ok]
      exact ⟨.lexical (specLexError e), rfl, fun _ _ => rfl⟩
    rw [post]
    apply WP.spec_bind generic
    intro e agree
    rw [WP.spec_ok]
    exact ⟨_, agree, fun _ _ => rfl⟩
  | Ok decision =>
    simp only [arrow_probe.DecisionPost] at post
    rw [post]
    cases decision
    case Declined =>
      apply WP.spec_bind generic
      intro e agree
      rw [WP.spec_ok]
      exact ⟨_, agree, fun _ _ => rfl⟩
    all_goals rw [WP.spec_ok]; rfl

private theorem selected_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (isAsync definite : Bool) (rest : Initial.Reply Full.Node)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (hit : Full.arrowDecisionReply (specSource src) ctx q.pos.val isAsync false =
      .hit (if definite then .definite else .possible) q.pos.val {}) :
    paren_arrow.start src s q isAsync definite ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.parenSelect
        (Full.arrowDecisionReply (specSource src) ctx q.pos.val isAsync false)
        (Full.parenArrowSelected (specSource src) ctx q.pos.val
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val) isAsync)
        rest)) next u ⦄ := by
  have body := paren_arrow.start_spec src s q ctx isAsync definite hm hc h h32 ih hit
  rw [hit]
  cases definite <;> exact body

private theorem last_failure (why : Initial.Failure) :
    Initial.choiceReply (.fail why) (.fail .miss) = (.fail why : Initial.Reply Full.Node) := by
  cases why <;> rfl

private theorem keep_failure {why : Initial.Failure} (ne : why ≠ .miss)
    (rest : Initial.Reply Full.Node) : Initial.choiceReply (.fail why) rest = .fail why := by
  cases why <;> first | rfl | contradiction

theorem delimited_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    delimited src s q ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.arrowChoices (specSource src) ctx q.pos.val q.depth.val
        (Full.parenArrowSelected (specSource src) ctx q.pos.val
          (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val)))) next u ⦄ := by
  unfold delimited Full.arrowChoices
  apply WP.spec_bind (candidate_spec src s.mode q ctx false hm hc)
  intro first plain
  cases first with
  | Ok b => exact selected_spec src s q ctx false b _ hm hc h h32 ih plain
  | Err e =>
    obtain ⟨why, agree, eq⟩ := plain
    rw [eq]
    by_cases miss : e = .Parse .Miss
    case neg =>
      rw [keep_failure (mt agree.miss_iff.mpr miss)]
      cases e with
      | Pending => rw [WP.spec_ok]; exact agree.done h
      | Parse reason =>
        cases reason
        case Miss => exact False.elim (miss rfl)
        all_goals rw [WP.spec_ok]; exact agree.done h
    rw [agree.miss_iff.mp miss, miss]
    dsimp only [Initial.choiceReply]
    apply WP.spec_bind (candidate_spec src s.mode q ctx true hm hc)
    intro second again
    cases second with
    | Ok b => exact selected_spec src s q ctx true b _ hm hc h h32 ih again
    | Err err =>
      obtain ⟨last, valid, result⟩ := again
      have answer := result (Full.parenArrowSelected (specSource src) ctx q.pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val) true) (.fail .miss)
      simp only [last_failure] at answer
      rw [answer, WP.spec_ok]
      exact valid.done h

end seedbed_typescript.parser.driver.arrow
