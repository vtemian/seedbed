import Proofs.TypeScript.Parser.FullSignalSynth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

theorem inspect_function {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .function) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, function_row, function_tail, method_tail, at_optional_items,
        at_optional_body, at_optional_name, at_optional, at_name, at_body, at_child, at_items,
        join_eq, ordinary_eq, boundary_eq, method_eq, Std.bind_ok, WP.spec_ok, row_body,
        row_constructor]
    case' SimpleArrow =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      simp only [view_row, view_join, h.optional ha, h.child hb, h.child hc, h.body_view hd]
    case' ParenArrow =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      simp only [view_row, view_join, h.optional ha, h.optional_items hb, h.items hc, h.optional hd, h.child he, h.body_view hf]
    case' GetAccessor =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      cases e <;>
        simp only [optional_present he, view_row, view_method, view_join, h.name_view ha, h.optional_items hb, h.items hc, h.optional hd, h.optional_body he]
    case' SetAccessor =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      cases e <;>
        simp only [optional_present he, view_row, view_method, view_join, h.name_view ha, h.optional_items hb, h.items hc, h.optional hd, h.optional_body he]
    case' FunctionDeclaration =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      cases e <;>
        simp only [optional_present he, view_row, view_method, view_join, h.optional_name ha, h.optional_items hb, h.items hc, h.optional hd, h.optional_body he]
    case' FunctionExpression =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_join, h.optional_name ha, h.optional_items hb, h.items hc, h.optional hd, h.body_view he]
    case' PropertyAssignment =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      cases rc
      simp only [view_row, view_join, h.optional_items ha, h.name_view hb, h.child hc]
    case' ShorthandPropertyAssignment =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      cases rc
      simp only [view_row, view_join, h.optional_items ha, h.name_view hb, h.optional hc]
    case' ValueGetter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      cases f <;>
        simp only [optional_present hf, view_row, view_method, view_join, h.optional_items ha, h.name_view hb, h.optional_items hc, h.items hd, h.optional he, h.optional_body hf]
    case' ValueSetter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      cases f <;>
        simp only [optional_present hf, view_row, view_method, view_join, h.optional_items ha, h.name_view hb, h.optional_items hc, h.items hd, h.optional he, h.optional_body hf]
    case' MethodDeclaration =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      cases f <;>
        simp only [optional_present hf, view_row, view_method, view_join, h.optional_items ha, h.name_view hb, h.optional_items hc, h.items hd, h.optional he, h.optional_body hf]
    case' Constructor =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, hd, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      cases d <;>
        simp only [optional_present hd, view_row, view_method, view_join, h.optional_items ha, h.items hb, h.optional hc, h.optional_body hd]
    all_goals
      erw [inspect_mk]
      simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_append, fields_cons,
        fields_optional, optional_many, fields_many, fields_nil, Full.FileSignal.Flow.join_empty,
        Full.FileSignal.Flow.empty_join, single_modifier, arrow_parameter, optFlow,
        neutral_functionStar, neutral_objectQuestion, neutral_objectBang, neutral_objectEqual,
        neutral_functionModifiers, Full.Node.acceptsAwait, Full.Node.childRoles,
        List.any_append, List.any_map, Function.comp_def] <;> rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
