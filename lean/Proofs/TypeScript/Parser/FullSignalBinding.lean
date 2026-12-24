import Proofs.TypeScript.Parser.FullSignalSynth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem replace_parameter {src : Source} {n : Full.Node}
    {fs : Full.Fields Full.Node Full.Kind.parameter.layout} {ms : Initial.Items Full.Node}
    (add : addModifiers ms n = some fs) (span : Span) (flags : Full.Flags) :
    Full.FileSignal.inspect src (.mk span .parameter fs flags) =
      let before := Full.FileSignal.inspect src n
      let f := (many src ms.values).join before.tail
      (⟨⟨f.meta, before.accepts && f.possible⟩, before.tail, .plain,
        flags.awaitContext, true, before.accepts, false⟩ : ReadRow) := by
  obtain ⟨_, k, fields, _⟩ := n
  cases k <;> try contradiction
  cases fields with
  | optionalMany old rest =>
    cases add
    erw [inspect_mk, inspect_mk]
    simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, Full.Node.childRoles,
      Full.Node.acceptsAwait, fields_append, optional_many, optMany, parameterTail,
      List.any_append, List.any_map, Function.comp_def]
    rfl

private theorem modified_param (out : full.Table) (mods : Flow) (r : Row) (a : Bool) :
    (paramRow a mods r.tail r.accepts).view out =
      let f := (mods.view out).join (r.view out).tail
      (⟨⟨f.meta, (r.view out).accepts && f.possible⟩, (r.view out).tail, .plain,
        a, true, (r.view out).accepts, false⟩ : ReadRow) := view_param ..

private theorem doc_accepts {src : Source} {t : Table} {table out : full.Table}
    {key : Option NodeId} {x : Option Full.Node}
    (h : Valid src out t table) (he : resolveOptional table key = some x) :
    docAccepts t key = !(x.any fun v => v.identifierIs src "this") := by
  cases key with
  | none => cases he; rfl
  | some i =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
    have tagEq := congrArg Full.FileSignal.Row.tag (h _ _ hv)
    change (lookup t i).tag.view = _ at tagEq
    change (!decide ((lookup t i).tag.view = .thisName)) = !v.identifierIs src "this"
    rw [tagEq, as_this]

theorem inspect_binding {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .binding) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, binding_single, binding_param, binding_this, binding_doc, binding_modified,
        Std.bind_ok, WP.spec_ok]
    case' SingleParameter =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      have label := congrArg Full.FileSignal.Row.tag (h _ _ ha)
      change (lookup t _).tag.view = _ at label
      simp only [view_param, view_zero, label, as_this, h.name_view ha]
    case' ThisParameter =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_param, view_zero, h.optional ha]
    case' JsDocParameter =>
      obtain ⟨key, hk, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨ty, ht, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [view_param, view_zero, view_join, h.optional_name hk, h.child ht, doc_accepts h hk]
      cases key
    case' Parameter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      have label := congrArg Full.FileSignal.Row.tag (h _ _ hc)
      change (lookup t _).tag.view = _ at label
      simp only [view_param, label, as_this, view_join, h.optional_items ha, h.optional hb, h.name_view hc, h.optional hd, h.optional he, h.optional hf]
    case ModifiedParameter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      rw [modified_param, h.items ha, h _ _ hb, replace_parameter rb]
    all_goals
      erw [inspect_mk]
      simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_append, fields_cons,
        fields_optional, optional_many, fields_many, fields_nil, Full.FileSignal.Flow.join_empty,
        Full.FileSignal.Flow.empty_join, optFlow, neutral_named,
        Full.Node.acceptsAwait, Full.Node.childRoles, parameterTail, List.any_append,
        List.any_map, Function.comp_def] <;> rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
