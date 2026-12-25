import Proofs.TypeScript.Parser.DriverBranchThen
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.branch

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {kw : Token} {pos : Nat} {test yes : Full.Node}
  {testId yesId : full.NodeId}

private theorem Ready.test_spec [src.Fresh] (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) :
    child lead .Test ⦃ next => HeadGoal src s lead ctx pos first
      (Full.branchTest src.spec ctx lead.q.pos.val (read src lead) kw) next t ⦄ := by
  let request := {lead.q with context := {lead.q.context with allow_in := true}}
  have hc : request.context = full.project (ctx.enter .allowIn) := by
    simp only [request, h.context]
    rfl
  simp only [child, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t request (.Node .Expression) (ctx.enter .allowIn) rfl h.mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec lead.q.pos.val) t r u
    (read src lead .expression (ctx.enter .allowIn) lead.q.pos.val) at post
  simp only [driver.resume, resume_statement]
  cases r with
  | Err err =>
    apply h.failure_spec .Test post
    intro why fail
    rw [Full.branchTest, Full.statementRead, fail]
    cases why <;> try rfl
    rw [Full.recoverExpression_miss]
    unfold Full.missingExpressionReply
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    simp only [resume, unpacked, advance_eq, Std.bind_ok, Full.branchTest,
      Full.statementRead, hit, valid.end_eq, Full.recoverExpression, Initial.choiceReply,
      Full.import_bind_hit, Full.prependReply_append]
    exact Ready.close_spec pos ready start valid.node_rel.2.2
private theorem Ready.opening_spec [src.Fresh] (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) :
    opening src t lead ⦃ next out => HeadGoal src s lead ctx pos first
      (Full.branchOpen src.spec ctx lead.q.pos.val (read src lead) kw) next out ⦄ := by
  rw [opening, Full.branchOpen]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .LeftParen .Required ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftParen = .leftParen by rfl] at post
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
    apply WP.spec_bind (Ready.test_spec pos ready start)
    intro next delivered
    rw [WP.spec_ok]
    exact delivered

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .if_statement ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_if_statement _ rfl, Full.ifReply]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwIf (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwIf = .kwIf by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    let lead : Lead := ⟨{q with pos := span.stop}, span.start, s.log.live⟩
    have ready : Ready src s t lead ctx tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, seen, low, high⟩
    rw [hit, Full.import_bind_hit]
    exact Ready.opening_spec q.pos.val ready (congrArg Span.start hs)

end seedbed_typescript.parser.driver.branch
