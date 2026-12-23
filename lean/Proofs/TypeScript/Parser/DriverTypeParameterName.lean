import Proofs.TypeScript.Parser.DriverParameterFront
import Proofs.TypeScript.Parser.DriverTypeParameterModifiers
import Proofs.TypeScript.Parser.DriverTypeParameterPublish
import Proofs.TypeScript.Parser.FullNames
import Spec.TypeScript.Full.ModifierGroupBounds
import Spec.TypeScript.Full.TypeParameterRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter_name

open Spec.TypeScript

structure Valid (src : Source) (t : full.Parser) (lead : Lead) (front : Full.TypeParamLead)
    (stop : Nat) : Prop where
  mods : full.resolveOptionalItems src (full.decode src t.nodes.val) lead.modifiers =
    some front.modifiers
  ident : full.Means src t lead.identifier front.ident
  first : ((front.modifiers.bind (·.values.head?)).getD front.ident).span.start = lead.start.val
  cursor : stop = lead.stop.val
  bounds : lead.start.val ≤ lead.stop.val ∧ lead.stop.val ≤ src.length

variable {src : Source} {s t u : full.Parser} {ctx : Initial.Context}
  {pos d q stop : Nat} {mods : Initial.Items Full.Node} {tr : Initial.Derivation}

theorem Valid.grow {lead : Lead} {front : Full.TypeParamLead}
    (valid : Valid src t lead front stop) (hp : t.nodes.val <+: u.nodes.val) :
    Valid src u lead front stop :=
  ⟨type_parameter.optional_items_grow valid.mods hp, valid.ident.grow hp, valid.first,
    valid.cursor, valid.bounds⟩

private theorem ident_committed
    (hit : Full.typeModifiersReply src ctx pos d = .hit (some mods) q tr) :
    Initial.run Full.grammar src d .identifier_reference ctx q ≠ .fail .miss := by
  obtain ⟨item, hs, key⟩ := (Full.typeModifiersReply_some hit).2
  cases d with
  | zero => intro bad; cases bad
  | succ d =>
    unfold Full.typeParameterName at key
    rw [Full.run_identifier_reference, hs, Full.nameReply, ite_eq_left key]
    intro bad
    cases bad

private theorem empty_trace (ext : full.Extends s t)
    (hit : Full.typeModifiersReply src ctx pos d = .hit none q tr)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    t.log.tokens = s.log.tokens := by
  obtain ⟨_, rfl⟩ := Full.typeModifiersReply_none hit
  obtain ⟨suffix, eq⟩ := ext.2.2.2
  rw [← eq, List.map_append] at tokens
  have empty : suffix.map specToken = [] := List.append_cancel_left tokens
  have gone : suffix = [] := by simpa using empty
  rw [← eq, gone, List.append_nil]

private theorem start_spec {items : full.Items} {p : full.Parsed} {ident : Full.Node}
    {last : Initial.Derivation}
    (hit : Full.typeModifiersReply src ctx pos d = .hit (some mods) q tr)
    (resolved : full.ItemsRel src t items mods q)
    (named : Initial.run Full.grammar src d .identifier_reference ctx q =
      .hit ident p.span.stop.val last)
    (rel : full.NodeRel src t p ident p.span.stop.val) :
    parameter.start_byte t items ⦃ k =>
      Valid src t ⟨some items, p.id, k, p.span.stop⟩ ⟨some mods, ident⟩ p.span.stop.val ⦄ := by
  obtain ⟨_, entry⟩ := (Full.typeModifiersReply_some hit).1
  rw [← Full.incremental_modifier_list (extra := fun _ => false)] at entry
  obtain ⟨_, _, _, _, hi, first, head, _, lt⟩ := Full.incremental_modifier_list_bounds entry
  have progress := Initial.Ranks.run_progress Full.grammar_checked (r := .identifier_reference)
    rfl hi named
  have ready : full.ItemsRel src t items mods items.span.stop.val := ⟨rfl, resolved.2⟩
  have hm : full.resolveOptionalItems src (full.decode src t.nodes.val) (some items) =
      some (some mods) := by
    rw [full.resolveOptionalItems, resolved.2]
    rfl
  apply WP.spec_mono (parameter.start_byte_spec ready head)
  intro k hk
  refine ⟨hm, rel.2.2, ?_, rfl, ?_, progress.2⟩
  · apply type_parameter.first_spec (first := k) hm rel
    intro v hv
    cases hv
    exact head.trans (congrArg some hk.symm)
  · change k.val ≤ p.span.stop.val
    rw [hk]
    exact lt.le.trans progress.1.le

theorem read_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read src s q ⦃ r t => full.Post (Valid (specSource src)) s r t
      (Full.typeParamLead (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  unfold read Full.typeParamLead
  apply WP.spec_bind (type_parameter_modifiers.read_spec src s q ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok pair =>
    obtain ⟨modifiers, pos⟩ := pair
    obtain ⟨values, _, tr, first, ⟨rfl, parts⟩, tokens⟩ := post
    have mode := hm.trans (congrArg specMode ext.1.symm)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, first, Initial.bindReply]
    apply WP.spec_bind (primary.parse_identifier_reference_spec src t { q with pos }
      ctx mode hc ext.2.1 h32)
    rintro ⟨r, u⟩ answer
    change full.NodePost (specSource src) t r u
      (Initial.run Full.grammar (specSource src) q.depth.val .identifier_reference ctx pos.val) at answer
    obtain ⟨more, result⟩ := answer
    have grow := ext.trans more
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨grow, ?_⟩
      cases e
      case Miss =>
        cases values with
        | some _ => exact False.elim (ident_committed first result.2)
        | none =>
          exact ⟨result.1.trans (empty_trace ext first tokens), by rw [result.2]; rfl⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
    | Ok p =>
      obtain ⟨ident, _, last, named, ⟨rfl, span, means⟩, trace⟩ := result
      have rel : full.NodeRel (specSource src) u p ident p.span.stop.val := ⟨rfl, span, means⟩
      simp only [Std.bind_ok, named, Initial.markReply]
      cases modifiers <;> cases values
      · erw [WP.spec_ok]
        have bounds := means.bounds
        rw [span] at bounds
        refine ⟨grow, _, _, _, rfl, ⟨rfl, means, congrArg Span.start span, rfl, bounds⟩, ?_⟩
        simp [trace, tokens, Initial.Derivation.append]
      · exact False.elim parts
      · exact False.elim parts
      · have kept := full.ItemsRel.grow parts more.2.2.1
        apply WP.spec_bind (start_spec first kept named rel)
        intro k valid
        rw [WP.spec_ok]
        refine ⟨grow, _, _, _, rfl, valid, ?_⟩
        simp [trace, tokens, Initial.Derivation.append]

end seedbed_typescript.parser.driver.type_parameter_name
