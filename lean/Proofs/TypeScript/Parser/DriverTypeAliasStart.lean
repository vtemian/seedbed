import Proofs.TypeScript.Parser.DriverTypeAliasRight
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_alias

open Spec.TypeScript

theorem after_parameters_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {lead : type_declaration.Lead}
    {ctx : Initial.Context} {v : Token × Full.Node} {first : Initial.Derivation}
    (h : Ready src s t lead ctx v first) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
      (Full.Read.run (Full.incremental Full.driverRules) src.spec lead.q.depth.val
        .type_parameters ctx lead.pos.val)) :
    after_parameters src u lead r ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.aliasParameters src.spec
        ctx lead.pos.val lead.q.depth.val Full.driverRules v))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  rw [Full.aliasParameters]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_parameters, h.valid.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        have current : Ready src s u lead ctx v first :=
          ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width,
            h.children, grow, h.valid.grow more, by rw [post.1, h.tokens]⟩
        rw [post.2, Initial.optReply, Initial.bindReply_pure]
        exact equal_spec (ps := none) current none lead.pos rfl h.valid.lo
      all_goals
        simp only [after_parameters, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ps, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have low := h.valid.lo.trans ((Full.Read.run_hit_le hit).trans rel.cursor.le)
    have params : Resolved src u (some items) (some ps) :=
      Option.map_eq_some_iff.mpr ⟨ps.items, rel.inner.2, rfl⟩
    rw [hit, rel.cursor, Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
    exact equal_spec (h.grow (next := tr) more seen) (some items) span.stop params low

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .type_alias_declaration ctx q.pos.val)) next t ⦄ := by
  rw [start, Full.run_incremental_type_alias_declaration _ rfl, Full.typeAliasDeclarationReply]
  apply WP.spec_bind (type_declaration.head_spec src s q .KwType ctx hm hc h h32 (by decide))
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok]
    all_goals refine Delivers.tagged _ _ _ ?_
    all_goals apply Delivers.done
    all_goals refine ⟨ext, ?_⟩
    case Miss => exact ⟨post.1, by erw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals erw [post]; rfl
  | Ok lead =>
    obtain ⟨v, _, tr, hit, valid, seen⟩ := post
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have req := valid.request
    have cursor := valid.cursor
    subst q
    have ready : Ready src s t lead ctx v tr := ⟨mode, hc, h, h32, ih, ext, cursor ▸ valid, seen⟩
    erw [hit, cursor, Full.import_bind_hit, WP.spec_ok]
    refine Delivers.tagged _ _ _ ?_
    let child := {lead.q with pos := lead.pos}
    apply Delivers.call (Nat.lt_succ_self _)
      (ih t child (.Delimited .TypeParameters) ctx rfl mode hc ext.2.1)
    intro r out post
    simp only [driver.resume, resume_type, resume]
    exact after_parameters_spec ready out r post

end seedbed_typescript.parser.driver.type_alias
