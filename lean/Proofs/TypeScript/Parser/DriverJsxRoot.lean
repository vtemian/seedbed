import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverUpdatePostfix
import Spec.TypeScript.Full.JsxRootRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_choice

open Spec.TypeScript

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {a : Initial.Reply Full.Node} {r : Reply}

private theorem finish_spec [src.Fresh] (update : Bool) (hm : ctx.mode = specMode s.mode)
    (post : nodePost src s a r t) :
    finish src t q update r ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.jsxRootResult src.spec ctx update q.pos.val a)) next t ⦄ := by
  obtain ⟨ext, result⟩ := post
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      obtain ⟨tokens, rfl⟩ := result
      cases update <;> simp only [finish, WP.spec_ok] <;> apply Delivers.done <;>
        exact ⟨ext, tokens, rfl⟩
    | Parse e =>
      cases e
      case Miss =>
        obtain ⟨_, rfl⟩ := result
        cases update <;> simp only [finish, failed, WP.spec_ok] <;>
          exact Delivers.done ⟨ext, rfl⟩
      case TooLarge =>
        rw [finish, WP.spec_ok]
        exact Delivers.done ⟨ext, result⟩
      all_goals rw [result, finish, WP.spec_ok]
      all_goals cases update <;> exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    obtain ⟨v, _, tr, rfl, ⟨p, rfl, rel⟩, tokens⟩ := result
    obtain ⟨rfl, span, «name»⟩ := rel
    cases update
    · simp only [finish, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact Delivers.done ⟨ext, v, _, _, rfl, ⟨p, rfl, rfl, span, «name»⟩, tokens⟩
    have mode := hm.trans (congrArg specMode ext.1.symm)
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src p.span.stop .Normal t.mode)
    simp only [specGoal, ← mode] at hs
    simp only [finish, Full.jsxRootResult, Initial.cutReply, ↓reduceIte, eq, Std.bind_ok, ← hs]
    cases item with
    | Err =>
      simp only [failed, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok item =>
      simp only [specScan, kind_eq, Std.bind_ok, show specTokenKind .Less = .less by rfl,
        show (specToken item).kind = specTokenKind item.kind by rfl]
      by_cases less : specTokenKind item.kind = .less
      · simp [less, failed, span, Initial.markReply]
        exact Delivers.done ⟨ext, rfl⟩
      · simp [less, Initial.markReply]
        exact Delivers.done ⟨ext, v, _, _, rfl, ⟨p, rfl, rfl, span, «name»⟩, tokens⟩

private theorem tag_spec [src.Fresh] (update : Bool) (hm : ctx.mode = specMode s.mode)
    (post : nodePost src s a r t) :
    resume src t (.Jsx (.Tag q update)) r ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.jsxRootResult src.spec ctx update q.pos.val a)) next u ⦄ := by
  have eq : resume src t (.Jsx (.Tag q update)) r =
      (do let step ← finish src t q update r; ok (step, t)) := rfl
  rw [eq]
  apply WP.spec_bind (finish_spec update hm post)
  intro k ok
  rw [WP.spec_ok]
  exact ok

theorem root_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (update : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project (ctx.enter (.jsx .expression))) (h : s.log.Valid)
    (ih : Children src q.depth.val) :
    let inner := ctx.enter (.jsx .expression)
    let call := Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
    Delivers src (q.depth.val + 1) (nodePost src s (Full.jsxRootResult src.spec inner
      update q.pos.val (Full.jsxRootRead inner call q.pos.val)))
      (.Call (.Node .JsxFragment) q (.Jsx (.Root q update))) s := by
  intro inner call
  apply Delivers.call (Nat.lt_succ_self _)
    (ih s q (.Node .JsxFragment) inner rfl hm hc h)
  intro r t answer
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, first⟩ := answer
    have eq : call .jsx_fragment inner q.pos.val = .fail .miss := first
    rw [Full.jsxRootRead, eq, Initial.choiceReply]
    have jump : resume src t (.Jsx (.Root q update)) (.Err (.Parse .Miss)) =
        ok (.Call (.Node .JsxElement) q (.Jsx (.Tag q update)), t) := by
      simp [resume, resume_jsx, root_result]
    rw [jump, WP.spec_ok]
    have linked : Linked src.spec t q.context inner := hc.symm ▸ Linked.root t ctx
    apply Delivers.call (Nat.lt_succ_self _) (ih t q (.Node .JsxElement) inner rfl
      (hm.trans (congrArg specMode ext.1.symm)) linked ext.2.1)
    intro r out post
    exact tag_spec update (ctx := inner) hm (dispatch.StagePost.retry ext tokens post)
  · have eq : resume src t (.Jsx (.Root q update)) r = resume src t (.Jsx (.Tag q update)) r := by
      cases r with
      | Ok => simp [resume, resume_jsx, root_result]
      | Err e =>
        cases e with
        | Pending => simp [resume, resume_jsx, root_result]
        | Parse p => cases p <;> first | contradiction | simp [resume, resume_jsx, root_result]
    rw [eq]
    exact tag_spec update (ctx := inner) hm (dispatch.StagePost.keep answer miss _)

end seedbed_typescript.parser.driver.jsx_choice
