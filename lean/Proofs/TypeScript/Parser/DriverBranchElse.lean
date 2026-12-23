import Proofs.TypeScript.Parser.DriverBranchEmit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.branch

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {kw : Token} {pos : Nat} {test yes : Full.Node}
  {testId yesId : full.NodeId}

private theorem Ready.else_spec (previous word : Initial.Derivation) (p : Nat)
    (h : Ready src s t lead ctx (previous.append word))
    (testRel : full.Means (specSource src) t testId test)
    (yesRel : full.Means (specSource src) t yesId yes) :
    child lead (.Else testId yesId) ⦃ next => Goal src s lead
      (Initial.prependReply previous (Full.branchLast ctx lead.start.val p test yes
        (Initial.prependReply word (Full.branchBody (specSource src) ctx lead.q.pos.val
          (read src lead))))) next t ⦄ := by
  simp only [child, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .Statement) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (read src lead .statement ctx lead.q.pos.val) at post
  simp only [driver.resume, resume_statement]
  cases r with
  | Err err =>
    apply h.failure_spec (.Else testId yesId) post
    intro why fail
    rw [Full.branchBody, fail]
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
    let history : Initial.Derivation := previous.append
      (⟨word.tokens ++ tr.tokens,
        ⟨.if_statement, "else", p, item.span.stop.val⟩ :: (word.marks ++ tr.marks)⟩ : Initial.Derivation)
    have ready : Ready src s u (lead.moved item.span.stop) ctx history :=
      ⟨next.mode, next.context, next.log, next.width, next.children, next.saved, next.ext,
        by simp [history, seen, h.tokens, Initial.Derivation.append], next.lo, next.hi⟩
    have final : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.id) = some (some v) := Option.map_eq_some_iff.mpr ⟨v, resolved, rfl⟩
    rw [Full.branchBody, hit]
    simp only [resume, advance_eq, Std.bind_ok]
    simpa [history, Full.branchLast, Full.recoverExpression, Initial.choiceReply,
      Initial.prependReply, Initial.markReply, Initial.optReply, Initial.bindReply,
      Initial.Derivation.append, Lead.moved] using
      ready.emit_spec (testRel.grow more.2.2.1) (yesRel.grow more.2.2.1) final last

theorem Ready.alternative_spec (h : Ready src s t lead ctx first)
    (testRel : full.Means (specSource src) t testId test)
    (yesRel : full.Means (specSource src) t yesId yes) (ending : yes.span.stop = lead.q.pos.val) :
    alternative src t lead testId yesId ⦃ next out => Goal src s lead
      (Initial.prependReply first (Full.branchElse (specSource src) ctx lead.start.val
        lead.q.pos.val (read src lead) test yes)) next out ⦄ := by
  rw [alternative, Full.branchElse]
  apply WP.spec_bind (import_token.take_spec src t lead.q.pos .KwElse (.Word lead.q.context) ctx
    h.mode h.ext.2.1 h.context)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .KwElse = .kwElse by rfl] at post
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e
    case Miss =>
      have ready : Ready src s u lead ctx first :=
        ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children,
          h.saved, grow, by rw [post.1, h.tokens], h.lo, h.hi⟩
      rw [post.2]
      simpa [Full.branchLast, Initial.bindReply, Initial.markReply, Initial.optReply,
        Initial.prependReply, Initial.Derivation.append] using
        ready.emit_spec (noId := none) (no := none)
          (testRel.grow more.2.2.1) (yesRel.grow more.2.2.1) rfl ending
    all_goals
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    rw [hit, Full.import_bind_hit]
    simp only [advance_eq, Std.bind_ok]
    apply WP.spec_bind (Ready.else_spec first word lead.q.pos.val ready
      (testRel.grow more.2.2.1) (yesRel.grow more.2.2.1))
    intro next delivered
    rw [WP.spec_ok]
    exact delivered

end seedbed_typescript.parser.driver.branch
