import Proofs.TypeScript.Parser.DriverScopedBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.«scoped»

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {head : Full.Node} {headId : full.NodeId}

private theorem close_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (testRel : full.Means src.spec t headId head) :
    close src t lead headId ⦃ next out => Goal src s lead
      (Initial.prependReply first (Full.withClose src.spec ctx lead.start.val
        lead.q.pos.val (read src lead) head)) next out ⦄ := by
  rw [close, Full.withClose]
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
    simp only [hit, Full.import_bind_hit, Full.prependReply_append, advance_eq, Std.bind_ok]
    apply WP.spec_bind (body_spec ready true (testRel.grow more.2.2.1))
    intro next delivered
    rw [WP.spec_ok]
    exact delivered

private theorem test_spec [src.Fresh] (h : Ready src s t lead ctx first) :
    test lead ⦃ next => Goal src s lead (Initial.prependReply first
      (Full.withTest src.spec ctx lead.start.val lead.q.pos.val (read src lead))) next t ⦄ := by
  let request := {lead.q with context := {lead.q.context with allow_in := true}}
  have hc : request.context = full.project (ctx.enter .allowIn) := by
    simp only [request, h.context]
    rfl
  simp only [test, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t request (.Node .Expression) (ctx.enter .allowIn) rfl h.mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec lead.q.pos.val) t r u
    (read src lead .expression (ctx.enter .allowIn) lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, after_test]
  cases r with
  | Err err =>
    apply reject_spec h post
    intro why fail
    rw [Full.withTest, Full.statementRead, fail]
    cases why <;> try rfl
    rw [Full.recoverExpression_miss]
    unfold Full.missingExpressionReply
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    simp only [unpacked, advance_eq, Std.bind_ok, Full.withTest,
      Full.statementRead, hit, valid.end_eq, Full.recoverExpression, Initial.choiceReply,
      Full.import_bind_hit, Full.prependReply_append]
    exact close_spec ready valid.node_rel.2.2

private theorem opening_spec [src.Fresh] (h : Ready src s t lead ctx first) :
    opening src t lead ⦃ next out => Goal src s lead
      (Initial.prependReply first (Full.withOpen src.spec ctx lead.start.val
        lead.q.pos.val (read src lead))) next out ⦄ := by
  rw [opening, Full.withOpen]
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
    simp only [hit, Full.import_bind_hit, Full.prependReply_append, advance_eq, Std.bind_ok]
    apply WP.spec_bind (test_spec ready)
    intro next delivered
    rw [WP.spec_ok]
    exact delivered

theorem with_start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    with_start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .with_statement ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_with_statement _ rfl, Full.withReply]
  simp only [with_start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwWith (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwWith = .kwWith by rfl] at post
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
    rw [hit, Full.import_bind_hit, hs]
    apply WP.spec_mono (opening_spec ready)
    rintro ⟨next, u⟩ result
    exact result.tagged _ _ _

end seedbed_typescript.parser.driver.«scoped»
