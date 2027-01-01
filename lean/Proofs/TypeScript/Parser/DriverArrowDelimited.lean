import Proofs.TypeScript.Parser.DriverArrowProbe
import Proofs.TypeScript.Parser.DriverParenStart
import Spec.TypeScript.Full.ArrowChoices
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow

open Spec.TypeScript

private def CandidatePost (pos : Nat) (probe : Bool → Initial.Reply Full.ArrowDecision)
    (selected : Bool → Bool → Initial.Reply Full.Node) (rest expected : Initial.Reply Full.Node) :
    core.result.Result Candidate error.ParseError → Prop
  | .Ok c => probe c.generic = .hit (if c.definite then .definite else .possible) pos {} ∧
      expected = selected c.generic c.definite
  | .Err .Miss => expected = rest
  | .Err (.Lexical e) => expected = .fail (.lexical (specLexError e))
  | .Err _ => False

private theorem pick_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync generic : Bool)
    (selected : Bool → Bool → Initial.Reply Full.Node) (rest : Initial.Reply Full.Node)
    (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    pick src mode q isAsync generic ⦃ r => CandidatePost q.pos.val
      (Full.arrowDecisionReply src.spec ctx q.pos.val isAsync) selected rest
      (Full.parenSelect (Full.arrowDecisionReply src.spec ctx q.pos.val isAsync generic)
        (selected generic) rest) r ⦄ := by
  unfold pick
  apply WP.spec_bind (arrow_probe.decide_spec src mode q ctx isAsync generic hm hc)
  intro result post
  cases result with
  | Err err =>
    cases err <;> simp only [arrow_probe.DecisionPost] at post
    all_goals rw [post, WP.spec_ok]; rfl
  | Ok decision =>
    simp only [arrow_probe.DecisionPost] at post
    cases decision <;> rw [WP.spec_ok]
    case Declined => rw [post]; rfl
    all_goals exact ⟨post, by rw [post]; rfl⟩

private theorem candidate_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (ctx : Initial.Context) (isAsync : Bool) (selected : Bool → Bool → Initial.Reply Full.Node)
    (rest : Initial.Reply Full.Node) (hm : ctx.mode = specMode mode)
    (hc : q.context = full.project ctx) :
    candidate src mode q isAsync ⦃ r => CandidatePost q.pos.val
      (Full.arrowDecisionReply src.spec ctx q.pos.val isAsync) selected rest
      (Full.parenSelect (Full.arrowDecisionReply src.spec ctx q.pos.val isAsync false)
        (selected false)
        (Full.genericSelect src.spec ctx q.pos.val isAsync (selected true) rest)) r ⦄ := by
  let fallback := Full.genericSelect src.spec ctx q.pos.val isAsync (selected true) rest
  unfold candidate
  apply WP.spec_bind (pick_spec src mode q ctx isAsync false selected fallback hm hc)
  intro first post
  cases first with
  | Ok c => rw [WP.spec_ok]; exact post
  | Err e =>
    cases e <;> simp only [CandidatePost] at post
    case Lexical => rw [WP.spec_ok]; exact post
    rw [post]
    unfold fallback Full.genericSelect
    rw [reader.Input.typed_eq]
    cases src.javascript
    · exact pick_spec src mode q ctx isAsync true selected rest hm hc
    · exact (WP.spec_ok _).mpr rfl

theorem delimited_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    delimited src s q ⦃ next u => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.arrowChoices src.spec ctx q.pos.val
        (Full.parenArrowSelected src.spec ctx q.pos.val
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)))) next u ⦄ := by
  let selected := Full.parenArrowSelected src.spec ctx q.pos.val
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
  let probe := Full.arrowDecisionReply src.spec ctx q.pos.val
  let after := Full.parenSelect (probe true false) (selected true false)
    (Full.genericSelect src.spec ctx q.pos.val true (selected true true) (.fail .miss))
  unfold delimited Full.arrowChoices
  apply WP.spec_bind (candidate_spec src s.mode q ctx false (selected false) after hm hc)
  intro first plain
  cases first with
  | Ok c =>
    obtain ⟨hit, eq⟩ := plain
    rw [eq]
    exact paren_arrow.start_spec src s q ctx false c.generic c.definite hm hc h h32 ih hit
  | Err e =>
    cases e <;> simp only [CandidatePost] at plain
    case Lexical =>
      rw [plain]
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨.refl h, rfl⟩
    rw [plain]
    unfold after probe
    apply WP.spec_bind (candidate_spec src s.mode q ctx true (selected true) (.fail .miss) hm hc)
    intro second again
    cases second with
    | Ok c =>
      obtain ⟨hit, eq⟩ := again
      rw [eq]
      exact paren_arrow.start_spec src s q ctx true c.generic c.definite hm hc h h32 ih hit
    | Err reason =>
      cases reason <;> simp only [CandidatePost] at again
      all_goals
        rw [again]
        simp only [failed, Std.bind_ok, WP.spec_ok]
      case Miss => exact Delivers.done ⟨.refl h, rfl, rfl⟩
      case Lexical => exact Delivers.done ⟨.refl h, rfl⟩

end seedbed_typescript.parser.driver.arrow
