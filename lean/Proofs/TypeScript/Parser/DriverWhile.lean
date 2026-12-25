import Proofs.TypeScript.Parser.DriverLoopCondition
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.loops

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


private theorem keyword_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (resolved : full.Means src.spec t stmtId stmt) :
    keyword src t lead stmtId ⦃ next out => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.Read.exportKeywordReply src.spec ctx lead.q.pos.val .kwWhile true)
        fun _ p => Full.loopCondition src.spec ctx (read src lead) lead.q.depth.val
          lead.start.val p (some stmt))) next out ⦄ := by
  rw [keyword]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .KwWhile (.RequiredWord lead.q.context) ctx
    h.mode h.ext.2.1 h.context)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwWhile = .kwWhile by rfl] at post
  cases r with
  | Err err =>
    cases err <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.requiredWord_committed post.2)
    case TooLarge => exact ⟨h.ext.trans more, post⟩
    all_goals
      refine ⟨h.ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    simp only [hit, Full.import_bind_hit, Full.prependReply_append, advance_eq, Std.bind_ok]
    exact opening_spec ready (.some (resolved.grow more.2.2.1))

private theorem doBody_spec [src.Fresh] (h : Ready src s t lead ctx first) :
    body lead none ⦃ next => Goal src s lead (Initial.prependReply first
      (Full.doBody src.spec ctx (read src lead) lead.q.depth.val
        lead.start.val lead.q.pos.val)) next t ⦄ := by
  rw [body, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .Statement) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue src.spec) t r u
    (read src lead .statement ctx lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.doBody, Full.branchBody]
  cases r with
  | Err err =>
    apply reject_spec h (.Body none) post
    intro why fail
    rw [fail]
    cases why <;> try rfl
    rw [Full.recoverExpression_miss]
    unfold Full.missingExpressionReply
    split <;> rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, ⟨item, rfl, rfl, span, valid⟩, seen⟩ := post
    have bounds := valid.bounds
    rw [span] at bounds
    have ready := h.move item.span.stop more (Full.Read.run_hit_le hit) bounds.2 (tr := tr) seen
    simp only [resume, cursor.unpack, advance_eq, Std.bind_ok, hit, Full.recoverExpression,
      Initial.choiceReply, Full.import_bind_hit, Full.prependReply_append]
    exact keyword_spec ready valid

theorem while_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q false ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .while_statement ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_while_statement _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwWhile (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwWhile = .kwWhile by rfl] at post
  cases r with
  | Err err =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    let lead : branch.Lead := ⟨{q with pos := span.stop}, span.start, s.log.live⟩
    have ready : Ready src s t lead ctx tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, seen, low, high⟩
    rw [hit, Full.import_bind_hit, hs]
    apply WP.spec_mono (opening_spec ready .none)
    rintro ⟨next, out⟩ delivered
    exact delivered.tagged _ _ _

theorem do_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q true ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .do_statement ctx q.pos.val)) k u ⦄ := by
  rw [Full.run_incremental_do_statement _ rfl]
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, ↓reduceIte]
  apply WP.spec_bind (import_token.take_spec src s q.pos .KwDo (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwDo = .kwDo by rfl] at post
  cases r with
  | Err err =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases err
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    let lead : branch.Lead := ⟨{q with pos := span.stop}, span.start, s.log.live⟩
    have ready : Ready src s t lead ctx tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, seen, low, high⟩
    rw [hit, Full.import_bind_hit, hs]
    apply WP.spec_bind (doBody_spec ready)
    intro next delivered
    rw [WP.spec_ok]
    exact delivered.tagged _ _ _

end seedbed_typescript.parser.driver.loops
