import Proofs.TypeScript.Parser.DriverAccessorPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.accessor_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context} {kw : Token}
  {tail : Tail} {n : Full.Node} {types : Option Full.Delimited} {ps : Full.Delimited}
  {first : Initial.Derivation} {pos : Usize} {ty : Option full.NodeId} {v : Option Full.Node}

private theorem body_spec (h : Ready src s t tail.head.key.lead ctx kw pos first)
    (valid : tail.Valid (specSource src) t n types ps)
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
      (calls src tail.head.key.lead .function_body (ctx.enter (.functionBody .ordinary)) pos.val)) :
    let l := tail.head.key.lead
    after_body u tail ty pos r ⦃ next out => delivers src s l
      (Initial.markReply .accessor_signature (if l.getter then "getter_body" else "setter_body")
        l.q.pos.val (Initial.prependReply first (Initial.bindReply
          (Initial.cutReply pos.val
            (calls src l .function_body (ctx.enter (.functionBody .ordinary)) pos.val))
          fun block stop =>
            .hit (Full.accessorNode ctx l.getter kw (n, types, ps, v) block.span.stop (some block))
              stop {}))) next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_body, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_body, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨block, _, tr, hit, ⟨item, rfl, rel⟩, seen⟩ := post
    have same : block.span.stop = item.span.stop.val := congrArg Span.stop rel.2.1
    have bound := rel.2.2.bounds.2
    rw [same] at bound
    have ready := h.push (tr := tr) (stop := item.span.stop) more
      ((Initial.run_hit_le hit).trans rel.1.le) seen
    have hb : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.id) = some (some block) := Option.map_eq_some_iff.mpr ⟨block, rel.2.2, rfl⟩
    rw [hit, rel.1]
    simp only [after_body, Initial.cutReply, Initial.bindReply, Initial.prependReply,
      Initial.Derivation.append, List.append_nil, same]
    exact emit_spec ready (valid.grow more) (arrow.optional_grow ht more.2.2.1) hb bound _

theorem finish_spec (h : Ready src s t tail.head.key.lead ctx kw pos first)
    (valid : tail.Valid (specSource src) t n types ps)
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v) :
    finish src t tail ty pos ⦃ next u => delivers src s tail.head.key.lead
      (endAt src tail.head.key.lead ctx kw (n, types, ps, v) pos.val first) next u ⦄ := by
  rw [finish, endAt, Full.accessorDone]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl]
    by_cases brace : specTokenKind x.kind = .leftBrace
    · simp only [ite_eq_left brace, WP.spec_ok]
      let scope := ctx.enter (.functionBody .ordinary)
      let q : full.Request := ⟨pos, tail.head.key.lead.q.depth, full.project scope⟩
      have mode : scope.mode = specMode t.mode := (Initial.Context.enter_mode _ _).trans h.mode
      rw [h.context]
      apply Delivers.call (Nat.lt_succ_self _)
        (h.children t q (.Node .FunctionBody) scope rfl mode rfl h.ext.2.1)
      intro r u post
      simp only [driver.resume, resume_signature, resume]
      exact body_spec h valid ht u r post
    simp only [ite_eq_right brace, Full.signatureFinish]
    let q := {tail.head.key.lead.q with pos}
    apply WP.spec_bind (signature.stop_spec src t q ctx h.mode h.context h.ext.2.1)
    rintro ⟨r, u⟩ ⟨more, post⟩
    have grow := h.ext.trans more
    cases r with
    | Err e =>
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
      case Miss => exact False.elim (Full.memberStopReply_committed post.2)
      case TooLarge => exact ⟨grow, post⟩
      all_goals
        refine ⟨grow, ?_⟩
        simp only [calls, signature.calls, q] at post ⊢
        rw [post]
        rfl
    | Ok ending =>
      obtain ⟨_, _, tr, hit, ⟨rfl, rfl, advance, bound⟩, seen⟩ := post
      have ready := h.push (tr := tr) (stop := ending) more advance seen
      simp only [calls, signature.calls, q] at hit ⊢
      rw [hit]
      simp only [Initial.bindReply, Initial.prependReply, Initial.Derivation.append, List.append_nil]
      exact emit_spec ready (valid.grow more) (arrow.optional_grow ht more.2.2.1)
        (body := none) (block := none) rfl bound _

end seedbed_typescript.parser.driver.accessor_signature
