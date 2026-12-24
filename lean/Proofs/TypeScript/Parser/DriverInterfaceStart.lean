import Proofs.TypeScript.Parser.DriverInterfaceRest
import Proofs.TypeScript.Parser.DriverCut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.interface

open Spec.TypeScript

structure Started (src : Slice U8) (s t : full.Parser) (lead : type_declaration.Lead)
    (ctx : Initial.Context) (v : Token × Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  ext : full.Extends s t
  valid : lead.Valid (specSource src) s lead.q t v lead.pos.val
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t : full.Parser} {lead : type_declaration.Lead}
  {ctx : Initial.Context} {v : Token × Full.Node} {first : Initial.Derivation}

private theorem clauses_spec (h : Started src s t lead ctx v first)
    (params : Option full.Items) (ps : Option Full.Delimited)
    (related : Related src t params (ps.map Full.Delimited.items)) (pos : Usize)
    (lo : lead.start.val ≤ pos.val) (hi : pos.val ≤ (specSource src).length) :
    clauses lead params pos ⦃ next => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.interfaceRest (specSource src)
        ctx (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val)
        v ps pos.val pos.val [] ((specSource src).length - pos.val + 1)))) next t ⦄ := by
  let header : Header := ⟨lead.saved, lead.start, lead.q.depth, lead.q.context, lead.ident, params⟩
  have ready : Ready src s t header ctx v ps pos.val first :=
    ⟨h.mode, h.context, h.log, h.width, h.children, h.valid.saved, h.ext, h.valid.first,
      h.valid.ident, related, lo, hi, h.tokens⟩
  have valid := list.Head.Valid.initial (specSource src) t lead.saved pos lead.q.depth
    lead.q.context pos (Nat.le_refl _) hi
  simp only [clauses, list.begin_eq, Std.bind_ok]
  exact rest_spec _ ready valid (Nat.lt_succ_self _)

theorem after_parameters_spec (h : Started src s t lead ctx v first) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (Initial.run (Full.incremental Full.driverRules) (specSource src) lead.q.depth.val
        .type_parameters ctx lead.pos.val)) :
    after_parameters u lead r ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.interfaceParameters (specSource src)
        ctx lead.pos.val lead.q.depth.val Full.driverRules v))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  have mode := h.mode.trans (congrArg specMode more.1.symm)
  simp only [Full.interfaceParameters]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_parameters, h.valid.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        have current : Started src s u lead ctx v first :=
          ⟨mode, h.context, h.log, h.width, h.children, grow, h.valid.grow more,
            by rw [post.1, h.tokens]⟩
        rw [post.2, Initial.optReply, Initial.bindReply_pure, after_parameters]
        apply WP.spec_bind (clauses_spec current none none rfl lead.pos h.valid.lo h.valid.hi)
        intro k result
        rw [WP.spec_ok]
        exact result
      all_goals
        simp only [after_parameters, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ps, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have current : Started src s u lead ctx v (first.append tr) :=
      ⟨mode, h.context, h.log, h.width, h.children, grow, h.valid.grow more,
        by simp [seen, h.tokens, Initial.Derivation.append]⟩
    have low := h.valid.lo.trans ((Initial.run_hit_le hit).trans rel.cursor.le)
    have params : Related src u (some items) ((some ps).map Full.Delimited.items) :=
      Option.map_eq_some_iff.mpr ⟨ps.items, rel.inner.2, rfl⟩
    rw [hit, rel.cursor, Initial.optReply, Full.import_bind_hit, Full.prependReply_append,
      after_parameters]
    apply WP.spec_bind (clauses_spec current (some items) (some ps) params span.stop low rel.bound)
    intro k result
    rw [WP.spec_ok]
    exact result

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .interface_declaration ctx q.pos.val)) next t ⦄ := by
  rw [start, Full.run_incremental_interface_declaration _ rfl, Full.interfaceReply]
  apply WP.spec_bind (type_declaration.head_spec src s q .KwInterface ctx hm hc h h32 (by decide))
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok]
    all_goals apply Delivers.tagged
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
    have ready : Started src s t lead ctx v tr := ⟨mode, hc, h, h32, ih, ext, cursor ▸ valid, seen⟩
    erw [hit, cursor, Full.import_bind_hit, WP.spec_ok]
    apply Delivers.tagged
    let child := {lead.q with pos := lead.pos}
    apply Delivers.call (Nat.lt_succ_self _)
      (ih t child (.Delimited .TypeParameters) ctx rfl mode hc ext.2.1)
    intro r out post
    simp only [driver.resume, resume_type, resume]
    exact after_parameters_spec ready out r post

end seedbed_typescript.parser.driver.interface
