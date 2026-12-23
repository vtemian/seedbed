import Proofs.TypeScript.Parser.DriverForAhead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_binding

open Spec.TypeScript


private theorem decode_list {src : Source} {t : full.Parser} {q : full.Request}
    {ctx : Initial.Context} {item : full.Parsed} {v : Full.Node}
    (hc : q.context = full.project ctx) (span : v.span = specSpan item.span)
    (resolved : full.Means src t item.id v) (kind : v.kind = .variableDeclarationList) :
    full.decodeNode src (full.decode src t.nodes.val)
      ⟨item.span, q.context, .LoopDeclarations item.id⟩ = some (Full.restoreListFlags ctx v) := by
  have limits := resolved.bounds
  rw [span] at limits
  change item.span.start.val ≤ item.span.stop.val ∧ item.span.stop.val ≤ src.length at limits
  obtain ⟨sp, k, fs, flags⟩ := v
  change k = _ at kind
  subst k
  unfold full.Means at resolved
  rw [full.decodeNode, ite_eq_left limits]
  change sp = specSpan item.span at span
  subst sp
  simp only [resolved, hc]
  rfl

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s.mode q ⦃ next => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .for_binding ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_for_binding _ rfl, Full.forBindingReply, start]
  apply WP.spec_bind (lead_spec src s.mode q.pos ctx hm)
  rintro _ rfl
  cases Full.forAhead (specSource src) ctx q.pos.val with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, failed, WP.spec_ok]
    exact Delivers.done ⟨.refl h, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    apply Delivers.tagged
    let child := {q with context := {q.context with allow_in := false}}
    have context : child.context = full.project (ctx.enter .disallowIn) := by
      simp only [child, hc]
      rfl
    apply Delivers.call (Nat.lt_succ_self _)
      (ih s child (.Node .DeclarationList) (ctx.enter .disallowIn) rfl hm context h)
    intro r t answer
    change dispatch.StagePost (NodeValue (specSource src)) s r t
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        q.depth.val .declaration_list (ctx.enter .disallowIn) q.pos.val) at answer
    obtain ⟨ext, post⟩ := answer
    simp only [resume, resume_statement]
    cases r with
    | Err err =>
      cases err with
      | Pending =>
        simp only [finish, WP.spec_ok]
        exact Delivers.done ⟨ext, post.1, by rw [post.2]; rfl⟩
      | Parse e =>
        cases e <;> simp only [finish, failed, Std.bind_ok, WP.spec_ok] <;> apply Delivers.done
        case Miss => exact ⟨ext, by rw [post.2]; rfl⟩
        case TooLarge => exact ⟨ext, post⟩
        all_goals exact ⟨ext, by rw [post]; rfl⟩
    | Ok value =>
      obtain ⟨decls, _, first, hit, ⟨p, rfl, rfl, span, valid⟩, seen⟩ := post
      have hd := decode_list hc span valid (Full.incremental_declaration_list_kind hit)
      rw [hit, finish]
      apply WP.spec_mono (publish_spec ext.2.1 h32 hd (full.decodeNode_span hd))
      rintro ⟨next, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
      · exact Delivers.done ⟨ext.trans more, Or.inl size⟩
      exact Delivers.done ⟨ext.trans more, _, _, _, rfl, ⟨item, rfl, rel⟩,
        by simp [log, seen, Initial.Derivation.append]⟩

theorem initial_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (ih : Children src q.depth.val) :
    initial q ⦃ next => Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .for_init ctx q.pos.val)) next s ⦄ := by
  rw [Full.run_incremental_for_init _ rfl, initial, WP.spec_ok]
  apply Delivers.choice (ih.cursorNode (q := q) .ForBinding rfl hm hc h)
  intro t ext _
  let target := {q with context := {q.context with allow_in := false}}
  have context : target.context = full.project (ctx.enter .disallowIn) := by
    simp only [target, hc]
    rfl
  simp only [retry, expression, WP.spec_ok]
  exact Delivers.forward (ih t target (.Node .Expression) (ctx.enter .disallowIn)
    rfl (hm.trans (congrArg specMode ext.1.symm)) context ext.2.1)

end seedbed_typescript.parser.driver.for_binding
