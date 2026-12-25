import Proofs.TypeScript.Parser.DriverForEmit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

theorem advance_spec [src.Fresh] (h : Ready src s t lead ctx first) (k : token.TokenKind)
    (mode : import_token.Mode) (phase : Phase) (arg : Initial.Reply Token)
    (next : Nat → Initial.Reply Full.Node)
    (no : arg ≠ .fail .miss)
    (take : import_token.take src t lead.q.pos k mode ⦃ r out => full.Post
      (import_token.Rel src.spec lead.q.pos.val) t r out arg ⦄)
    (after : ∀ (u : full.Parser) (p : Usize) (tr : Initial.Derivation),
      full.Extends t u → Ready src s u (lead.moved p) ctx (first.append tr) →
      child (lead.moved p) phase ⦃ step => Goal src s lead
        (Initial.prependReply (first.append tr) (next p.val)) step u ⦄) :
    advance_part src t lead (k, mode) phase ⦃ step out => Goal src s lead
      (Initial.prependReply first (Initial.bindReply arg (fun _ q => next q))) step out ⦄ := by
  rw [advance_part]
  apply WP.spec_bind take
  rintro ⟨r, u⟩ ⟨more, post⟩
  cases r with
  | Err err =>
    cases err <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (no post.2)
    case TooLarge => exact ⟨h.ext.trans more, post⟩
    all_goals
      refine ⟨h.ext.trans more, ?_⟩
      rw [post]
      rfl
  | Ok span =>
    obtain ⟨_, _, word, hit, ⟨_, rfl, _, low, high⟩, seen⟩ := post
    have ready := h.move span.stop more low high (tr := word) seen
    simp only [hit, Full.import_bind_hit, Full.prependReply_append, advance_eq, Std.bind_ok]
    apply WP.spec_bind (after u span.stop word more ready)
    intro step delivered
    rw [WP.spec_ok]
    exact delivered

theorem required_spec [src.Fresh] {phase : Phase} {err : dispatch.StageError}
    {rel : full.Parser → dispatch.Value → Full.Node → Nat → Prop} {z : Initial.Reply Full.Node}
    (h : Ready src s t lead ctx first) (post : dispatch.StagePost rel t (.Err err) u z)
    (next : Full.Node → Nat → Initial.Reply Full.Node)
    (required : absent src u lead phase = do
      let k ← missing_expression src u lead.q.pos
      ok (k, u)) :
    resume src u lead phase (.Err err) ⦃ k out => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.recoverExpression src.spec ctx lead.q.pos.val z) next))
      k out ⦄ := by
  apply reject_spec h phase post
  · intro more _ miss
    rw [required, miss, Full.recoverExpression_miss]
    apply WP.spec_bind (missing_expression_spec src s u ctx lead.q.pos
      (h.mode.trans (congrArg specMode more.1.symm)) (h.ext.trans more)
      (depth := lead.q.depth.val + 1))
    intro k delivered
    rw [WP.spec_ok]
    unfold Full.missingExpressionReply at delivered ⊢
    cases hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal <;>
      rw [hs] at delivered <;> exact delivered
  · intro why ne fail
    rw [fail]
    cases why <;> first | rfl | exact False.elim (ne rfl)

theorem body_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (valid : tail.Valid src t ctx head partValue) :
    child lead (.Body tail) ⦃ next => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.branchBody src.spec ctx lead.q.pos.val (read src lead))
        (Full.forBuild ctx head partValue))) next t ⦄ := by
  simp only [child, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .Statement) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue src.spec) t r u
    (read src lead .statement ctx lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.branchBody]
  cases r with
  | Err err => exact required_spec (phase := .Body tail) h post _ rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, ⟨item, rfl, rfl, span, resolved⟩, seen⟩ := post
    have bounds := resolved.bounds
    rw [span] at bounds
    have ready := h.move item.span.stop more (Full.Read.run_hit_le hit) bounds.2 (tr := tr) seen
    have last : v.span.stop = item.span.stop.val := congrArg Span.stop span
    have built := emit_spec ready start (valid.grow more) resolved last
    simpa [resume, cursor.unpack, advance_eq, hit, Full.recoverExpression, Initial.choiceReply,
      Initial.bindReply, Full.forBuild, valid.selected, Initial.prependReply, Initial.Derivation.append]
        using! built

theorem close_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (valid : tail.Valid src t ctx head partValue) :
    close src t lead tail ⦃ next out => Goal src s lead (Initial.prependReply first
      (Full.forClose src.spec ctx (read src lead) head partValue lead.q.pos.val))
      next out ⦄ := by
  rw [close, Full.forClose]
  apply advance_spec h _ _ _ _ _ Full.import_required_noMiss
    (import_token.take_spec src t lead.q.pos .RightParen .Required ctx h.mode h.ext.2.1 trivial)
  intro u p tr more ready
  exact body_spec ready start (valid.grow more)

end seedbed_typescript.parser.driver.for_loop
