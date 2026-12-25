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
  ⟨full.resolveOptionalItems_grow valid.mods hp, valid.ident.grow hp, valid.first,
    valid.cursor, valid.bounds⟩

private theorem ident_committed {src : Full.Read.Input}
    (hit : Full.typeModifiersReply src ctx pos d = .hit (some mods) q tr) :
    Full.Read.run Full.grammar src d .identifier_reference ctx q ≠ .fail .miss := by
  obtain ⟨item, hs, key⟩ := (Full.typeModifiersReply_some hit).2
  cases d with
  | zero => intro bad; cases bad
  | succ d =>
    unfold Full.typeParameterName at key
    rw [Full.Read.run_identifier_reference, hs, Full.nameReply, ite_eq_left key]
    intro bad
    cases bad

private theorem empty_trace {src : Full.Read.Input} (ext : full.Extends s t)
    (hit : Full.typeModifiersReply src ctx pos d = .hit none q tr)
    (tokens : seedbed_typescript.trace.view t.log.entries = seedbed_typescript.trace.view s.log.entries ++ tr.observed) :
    t.log.entries = s.log.entries := by
  obtain ⟨_, rfl⟩ := Full.typeModifiersReply_none hit
  obtain ⟨suffix, eq⟩ := ext.2.2.2
  have seen := trace.Trace.tokens_of_seen tokens
  simp only [trace.Trace.tokens, ← eq, List.map_append] at seen
  have empty : (suffix.map trace.Slot.token).map specToken = [] := List.append_cancel_left seen
  have gone : suffix = [] := by simpa using empty
  rw [← eq, gone, List.append_nil]

private theorem start_spec {src : Full.Read.Input} {items : full.Items} {p : full.Parsed} {ident : Full.Node}
    {last : Initial.Derivation}
    (hit : Full.typeModifiersReply src ctx pos d = .hit (some mods) q tr)
    (resolved : full.ItemsRel src t items mods q)
    (named : Full.Read.run Full.grammar src d .identifier_reference ctx q =
      .hit ident p.span.stop.val last)
    (rel : full.NodeRel src t p ident p.span.stop.val) :
    parameter.start_byte t items ⦃ k =>
      Valid src t ⟨some items, p.id, k, p.span.stop⟩ ⟨some mods, ident⟩ p.span.stop.val ⦄ := by
  obtain ⟨_, entry⟩ := (Full.typeModifiersReply_some hit).1
  rw [← Full.incremental_modifier_list (extra := fun _ => false)] at entry
  obtain ⟨_, _, _, _, hi, first, head, _, lt⟩ := Full.incremental_modifier_list_bounds entry
  have progress := Full.Read.run_progress Full.grammar_checked (r := .identifier_reference)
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

theorem read_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read src s q ⦃ r t => full.Post (Valid src.spec) s r t
      (Full.typeParamLead src.spec ctx q.pos.val q.depth.val) ⦄ := by
  unfold read Full.typeParamLead
  step with type_parameter_modifiers.read_spec src s q ctx hm hc h h32 as ⟨r, t, answer⟩
  obtain ⟨ext, post⟩ := answer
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
    step with primary.read_identifier_reference_spec src t { q with pos }
      ctx mode hc ext.2.1 h32 as ⟨r, u, answer⟩
    change full.NodePost src.spec t r u
      (Full.Read.run Full.grammar src.spec q.depth.val .identifier_reference ctx pos.val) at answer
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
      have rel : full.NodeRel src.spec u p ident p.span.stop.val := ⟨rfl, span, means⟩
      simp only [Std.bind_ok, named, Initial.markReply]
      cases modifiers <;> cases values
      · erw [WP.spec_ok]
        have bounds := means.bounds
        rw [span] at bounds
        refine ⟨grow, _, _, _, rfl, ⟨rfl, means, congrArg Span.start span, rfl, bounds⟩, ?_⟩
        simp [trace, tokens]
      · exact False.elim parts
      · exact False.elim parts
      · have kept := full.ItemsRel.grow parts more.2.2.1
        apply WP.spec_bind (start_spec first kept named rel)
        intro k valid
        rw [WP.spec_ok]
        refine ⟨grow, _, _, _, rfl, valid, ?_⟩
        simp [trace, tokens]

end seedbed_typescript.parser.driver.type_parameter_name
