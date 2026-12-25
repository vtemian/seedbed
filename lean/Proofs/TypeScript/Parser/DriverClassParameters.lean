import Proofs.TypeScript.Parser.DriverClassHeritage
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {kw : Token} {mods : Option (Initial.Items Full.Node)} {first : Initial.Derivation}
  {«name» : Option full.NodeId} {id : Option Full.Node} {pos : Usize}

private theorem clauses_spec [src.Fresh] (h : Started src s t lead ctx mods kw pos.val first)
    (key : Ident src t «name» id) (params : Option full.Items) (ps : Option Full.Delimited)
    (related : Related src t params (ps.map Full.Delimited.items)) :
    clauses lead «name» params pos ⦃ next => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classHeritage src.spec
        ctx (calls src lead) ⟨lead.expression, mods, kw, lead.q.pos.val, id, ps⟩
        pos.val pos.val [] (src.spec.bytes.length - pos.val + 1)))) next t ⦄ := by
  let header : Header := ⟨lead, «name», params⟩
  let v : Full.ClassLead := ⟨lead.expression, mods, kw, lead.q.pos.val, id, ps⟩
  have ready : Ready src s t header ctx v pos.val first := ⟨h, rfl, rfl, key, related⟩
  have valid := list.Head.Valid.initial src.spec t lead.saved pos lead.q.depth
    lead.q.context pos (Nat.le_refl _) h.hi
  simp only [clauses, list.begin_eq, Std.bind_ok]
  exact rest_spec _ ready valid (Nat.lt_succ_self _)

private theorem after_parameters_spec [src.Fresh] (h : Started src s t lead ctx mods kw pos.val first)
    (key : Ident src t «name» id) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
      (calls src lead .type_parameters ctx pos.val)) :
    after_parameters u lead «name» pos r ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classParameters src.spec
        ctx pos.val (calls src lead) lead.expression mods kw lead.q.pos.val id))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  rw [Full.classParameters]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_parameters, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, Initial.bindReply_pure, after_parameters]
        apply WP.spec_bind (clauses_spec (h.move more post.1) (key.grow more) none none rfl)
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
    have low := (Full.Read.run_hit_le hit).trans rel.cursor.le
    have current := h.push (tr := tr) more low rel.bound seen
    have params : Related src u (some items) ((some ps).map Full.Delimited.items) :=
      Option.map_eq_some_iff.mpr ⟨ps.items, rel.inner.2, rfl⟩
    rw [hit, rel.cursor, Initial.optReply, Full.import_bind_hit, Full.prependReply_append,
      after_parameters]
    apply WP.spec_bind (clauses_spec (pos := span.stop) current (key.grow more) (some items)
      (some ps) params)
    intro k result
    rw [WP.spec_ok]
    exact result

theorem parameters_spec [src.Fresh] (h : Started src s t lead ctx mods kw pos.val first)
    (key : Ident src t «name» id) :
    parameters lead «name» pos ⦃ next => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classParameters src.spec
        ctx pos.val (calls src lead) lead.expression mods kw lead.q.pos.val id))) next t ⦄ := by
  rw [parameters, WP.spec_ok]
  let child := {lead.q with pos}
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t child (.Delimited .TypeParameters) ctx rfl h.mode h.context h.ext.2.1)
  intro r out post
  simp only [driver.resume, resume_class, resume]
  exact after_parameters_spec h key out r post

end seedbed_typescript.parser.driver.class_definition
