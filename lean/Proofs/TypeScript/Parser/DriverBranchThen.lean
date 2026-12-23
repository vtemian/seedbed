import Proofs.TypeScript.Parser.DriverBranchElse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.branch

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {kw : Token} {pos : Nat} {test yes : Full.Node}
  {testId yesId : full.NodeId}

abbrev HeadGoal (src : Slice U8) (s : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (pos : Nat) (first : Initial.Derivation) (a : Initial.Reply Full.BranchHead) :=
  Goal src s lead (Full.branchAfterHead (specSource src) ctx pos (read src lead)
    (Initial.prependReply first a))

private theorem Ready.then_spec (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val)
    (testRel : full.Means (specSource src) t testId test) :
    child lead (.Then testId) ⦃ next => HeadGoal src s lead ctx pos first
      (Full.branchThen (specSource src) ctx lead.q.pos.val (read src lead) kw test) next t ⦄ := by
  simp only [child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .Statement) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (read src lead .statement ctx lead.q.pos.val) at post
  simp only [driver.resume, resume_statement]
  cases r with
  | Err err =>
    apply h.failure_spec (.Then testId) post
    intro why fail
    rw [Full.branchThen, Full.branchBody, fail]
    cases why <;> try rfl
    rw [Full.recoverExpression_miss]
    unfold Full.missingExpressionReply
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, ⟨item, rfl, rfl, span, resolved⟩, seen⟩ := post
    have bounds := resolved.bounds
    rw [span] at bounds
    have next := h.move item.span.stop more (Initial.run_hit_le hit) bounds.2 (tr := tr) seen
    have last : v.span.stop = item.span.stop.val := congrArg Span.stop span
    let history : Initial.Derivation :=
      ⟨first.tokens ++ tr.tokens,
        ⟨.if_statement, "then", pos, item.span.stop.val⟩ :: (first.marks ++ tr.marks)⟩
    have ready : Ready src s u (lead.moved item.span.stop) ctx history :=
      ⟨next.mode, next.context, next.log, next.width, next.children, next.saved, next.ext,
        next.tokens, next.lo, next.hi⟩
    have body : Full.branchBody (specSource src) ctx lead.q.pos.val (read src lead) =
        .hit v item.span.stop.val tr := by rw [Full.branchBody, hit]; rfl
    simp only [resume, advance_eq, Std.bind_ok, HeadGoal, Full.branchThen_hit _ _ body, start]
    exact ready.alternative_spec (testRel.grow more.2.2.1) resolved last

theorem Ready.close_spec (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val)
    (testRel : full.Means (specSource src) t testId test) :
    close src t lead testId ⦃ next out => HeadGoal src s lead ctx pos first
      (Full.branchClose (specSource src) ctx lead.q.pos.val (read src lead) kw test) next out ⦄ := by
  rw [close, Full.branchClose]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .RightParen .Required ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .RightParen = .rightParen by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact ⟨h.ext.trans more, post⟩
    all_goals
      refine ⟨h.ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    simp only [HeadGoal, hit, Full.import_bind_hit, Full.prependReply_append, advance_eq, Std.bind_ok]
    apply WP.spec_bind (Ready.then_spec pos ready start (testRel.grow more.2.2.1))
    intro next delivered
    rw [WP.spec_ok]
    exact delivered

end seedbed_typescript.parser.driver.branch
