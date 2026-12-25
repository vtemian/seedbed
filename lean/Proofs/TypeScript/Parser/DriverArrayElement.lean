import Proofs.TypeScript.Parser.DriverBindingStart
import Proofs.TypeScript.Parser.DriverSpread
import Spec.TypeScript.Full.ArrayElementRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

private theorem after_keep {src : reader.Input} {s : full.Parser} {q : full.Request} {r : Reply}
    (hne : r ≠ .Err (.Parse .Miss)) : resume src s (.AfterSpread q) r = ok (.Done r, s) := by
  cases r with
  | Ok => simp only [resume, after_spread_choice, Std.bind_ok]
  | Err err =>
    cases err with
    | Pending => simp only [resume, after_spread_choice, Std.bind_ok]
    | Parse e => cases e <;> first | exact False.elim (hne rfl) | simp only [resume, after_spread_choice, Std.bind_ok]

private theorem choice_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (owner : Rule)
    (ctx other : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (mode : other.mode = specMode s.mode)
    (context : (q.freshAt q.pos).context = full.project other)
    (h : s.log.Valid) (ih : Children src q.depth.val)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (Full.spreadChoice owner q.pos.val
      (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
        .spread_element ctx q.pos.val)
      (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
        .assignment_expression other q.pos.val)))
      (.Call (.Node .SpreadElement) q (.AfterSpread (q.freshAt q.pos))) s := by
  apply Delivers.call (Nat.lt_succ_self _) (ih.cursorNode (q := q) .SpreadElement rfl hm hc h)
  intro r t post
  change dispatch.StagePost (dispatch.CursorValue src.spec q.pos.val) s r t
    (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
      .spread_element ctx q.pos.val) at post
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, failed⟩ := post
    simp only [resume, after_spread_choice, Std.bind_ok, WP.spec_ok, Full.spreadChoice, failed]
    apply Delivers.call (Nat.lt_succ_self _)
      (ih.cursorNode (q := q.freshAt q.pos) (ctx := other) .AssignmentExpression rfl
        (by rw [ext.1, mode]) context ext.2.1)
    intro r out answer
    rw [resume, WP.spec_ok]
    apply Delivers.done
    exact dispatch.StagePost.retry ext tokens
      (dispatch.StagePost.tagged answer owner "assignment" q.pos.val quiet)
  · rw [after_keep miss, WP.spec_ok, Full.spreadChoice]
    exact Delivers.done ((dispatch.StagePost.tagged post owner "spread" q.pos.val quiet).keep miss _)

theorem argument_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    argument q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .argument ctx q.pos.val)) next s ⦄ := by
  let inner := (ctx.enter .allowIn).enter .expression
  let child := { q with context :=
    { q.context with allow_in := true, allow_arrow_return := true, decorator := false } }
  have project : child.context = full.project inner := by
    simp only [child, hc]
    rfl
  rw [Full.run_incremental_argument _ rfl]
  simp only [argument, choice, full.Request.fresh_assignment_eq, Std.bind_ok, WP.spec_ok]
  exact choice_spec src s child .argument inner inner hm project hm project h ih

private theorem element_post {src : Source} {pos : Nat} {s t : full.Parser} {r : Reply}
    {answer : Initial.Reply Full.Node}
    (ordinary : ∀ v q tr, answer = .hit v q tr → v.kind ≠ .omittedExpression)
    (post : dispatch.StagePost (dispatch.CursorValue src pos) s r t answer) :
    dispatch.StagePost (dispatch.ElementValue src pos) s r t answer := by
  obtain ⟨ext, result⟩ := post
  refine ⟨ext, ?_⟩
  cases r with
  | Err err => cases err <;> exact result
  | Ok x =>
    obtain ⟨v, q, tr, hit, rel, tokens⟩ := result
    refine ⟨v, q, tr, hit, ?_, tokens⟩
    rw [dispatch.ElementValue, ite_eq_right (ordinary v q tr hit)]
    exact rel

theorem element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    element src s q ⦃ next t => Delivers src (q.depth.val + 1) (binding_element.result src q.pos.val s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .array_element ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_array_element _ rfl, Full.arrayElementReply]
  unfold element
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok token =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal =
        .ok (specToken token) := hi.symm
    have bounds := (reader.scan_valid scan).1.1.bounds
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken token).kind = specTokenKind token.kind by rfl,
      show specTokenKind .Comma = .comma by rfl]
    by_cases comma : specTokenKind token.kind = .comma
    case neg =>
      simp only [ite_eq_right comma, ↓reduceIte, choice, full.Request.fresh_assignment_eq,
        Std.bind_ok, WP.spec_ok]
      apply Delivers.mono (choice_spec src s q .array_element ctx (ctx.enter .freshAssignment)
        hm hc hm (q.freshAt_project q.pos hc) h ih)
      intro r t post
      refine element_post ?_ post
      intro v stop tr hit
      exact Full.spreadChoice_not_omitted (extra := Full.driverRules) hit
    simp only [ite_eq_left comma, Bool.false_eq_true, ↓reduceIte]
    exact binding_element.elision_spec src s q ctx .array_element token hc h h32
      (Nat.le_trans bounds.1 bounds.2)

end seedbed_typescript.parser.driver.array
