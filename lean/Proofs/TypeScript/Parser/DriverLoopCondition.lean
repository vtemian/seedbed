import Proofs.TypeScript.Parser.DriverLoopEmit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.loops

open Spec.TypeScript branch

variable {src : Slice U8} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


inductive Prior (src : Source) (t : full.Parser) : Option full.NodeId → Option Full.Node → Prop
  | none : Prior src t none none
  | some {i v} (h : full.Means src t i v) : Prior src t (some i) (some v)

variable {prior : Option full.NodeId} {node : Option Full.Node}

theorem Prior.grow (priorRel : Prior (specSource src) t prior node) (more : full.Extends t u) :
    Prior (specSource src) u prior node := by
  cases priorRel with
  | none => exact .none
  | some rel => exact .some (rel.grow more.2.2.1)

theorem close_spec (h : Ready src s t lead ctx first) (priorRel : Prior (specSource src) t prior node)
    (testRel : full.Means (specSource src) t valueId value) :
    close src t lead prior valueId ⦃ next out => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.typeCloseRequired (specSource src) ctx lead.q.pos.val .rightParen)
        (fun _ stop => Full.loopEnd (specSource src) ctx (read src lead) lead.q.depth.val
          lead.start.val stop node value))) next out ⦄ := by
  rw [close]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .RightParen .Required ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .RightParen = .rightParen by rfl] at post
  cases r with
  | Err err =>
    cases err <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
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
    have later := testRel.grow more.2.2.1
    cases priorRel with
    | none =>
      apply WP.spec_bind (whileBody_spec ready later)
      intro next delivered
      rw [WP.spec_ok]
      exact delivered
    | some rel => exact terminate_spec ready (rel.grow more.2.2.1) later

theorem test_spec (h : Ready src s t lead ctx first) (priorRel : Prior (specSource src) t prior node) :
    test lead prior ⦃ next => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.statementRead (specSource src) ctx lead.q.pos.val (read src lead))
        (fun v q =>
          Initial.bindReply (Full.typeCloseRequired (specSource src) ctx q .rightParen)
            (fun _ stop => Full.loopEnd (specSource src) ctx (read src lead) lead.q.depth.val
              lead.start.val stop node v)))) next t ⦄ := by
  let request := {lead.q with context := {lead.q.context with allow_in := true}}
  have hc : request.context = full.project (ctx.enter .allowIn) := by
    simp only [request, h.context]
    rfl
  simp only [test, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t request (.Node .Expression) (ctx.enter .allowIn) rfl h.mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue (specSource src) lead.q.pos.val) t r u
    (read src lead .expression (ctx.enter .allowIn) lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.statementRead]
  cases r with
  | Err err =>
    apply reject_spec h (.Test prior) post
    intro why fail
    rw [fail]
    cases why <;> try rfl
    rw [Full.recoverExpression_miss]
    unfold Full.missingExpressionReply
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    simp only [resume, unpacked, advance_eq, Std.bind_ok, hit, valid.end_eq, Full.recoverExpression,
      Initial.choiceReply, Full.import_bind_hit, Full.prependReply_append]
    exact close_spec ready (priorRel.grow more) valid.node_rel.2.2

theorem opening_spec (h : Ready src s t lead ctx first)
    (priorRel : Prior (specSource src) t prior node) :
    opening src t lead prior ⦃ next out => Goal src s lead (Initial.prependReply first
      (Full.loopCondition (specSource src) ctx (read src lead) lead.q.depth.val
        lead.start.val lead.q.pos.val node)) next out ⦄ := by
  rw [opening, Full.loopCondition]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .LeftParen .Required ctx
    h.mode h.ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .LeftParen = .leftParen by rfl] at post
  cases r with
  | Err err =>
    cases err <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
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
    apply WP.spec_bind (test_spec ready (priorRel.grow more))
    intro next delivered
    rw [WP.spec_ok]
    exact delivered

end seedbed_typescript.parser.driver.loops
