import Proofs.TypeScript.Parser.FullSignalSynth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem none_found {α : Type} (xs : List α) : (xs.any fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private inductive FnCase where
  | method | other

private def fnCase : full.Kind → FnCase
  | .ValueSetter .. | .ValueGetter .. | .Constructor .. | .MethodDeclaration .. => .method
  | _ => .other

private theorem inspect_fn_method {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .function) (sub : fnCase n.kind = .method) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, function_row, method_tail, at_optional_items, at_optional_body,
        at_optional, at_name, at_items, join_eq, method_eq, Std.bind_ok, WP.spec_ok, row_body]
    case' ValueGetter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      cases f <;>
        simp only [optional_present hf, view_row, view_method, view_join, h.optional_items ha, h.name_view hb, h.optional_items hc, h.items h_d, h.optional he, h.optional_body hf]
    case' ValueSetter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      cases f <;>
        simp only [optional_present hf, view_row, view_method, view_join, h.optional_items ha, h.name_view hb, h.optional_items hc, h.items h_d, h.optional he, h.optional_body hf]
    case' MethodDeclaration =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      cases f <;>
        simp only [optional_present hf, view_row, view_method, view_join, h.optional_items ha, h.name_view hb, h.optional_items hc, h.items h_d, h.optional he, h.optional_body hf]
    case' Constructor =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      cases d <;>
        simp only [optional_present h_d, view_row, view_method, view_join, h.optional_items ha, h.items hb, h.optional hc, h.optional_body h_d]
    all_goals
      erw [inspect_mk]
      simp [Full.Fields.childRoles, fields_append, fields_cons, fields_nil,
        Full.FileSignal.Flow.join_empty, optFlow, neutral_functionStar,
        neutral_objectQuestion, neutral_objectBang]
      simp only [fields_optional]
      repeat' first | erw [optional_many _ _ _ _ rfl] | erw [fields_many _ _ _ _ rfl]
      simp [Full.FileSignal.Flow.empty_join,
        Full.Node.acceptsAwait, Full.Node.kind, Full.Node.childRoles,
        Full.Fields.childRoles, List.any_append, List.any_map, Function.comp_def, none_found]
      rfl
  next => contradiction

private theorem inspect_fn_other {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .function) (sub : fnCase n.kind = .other) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, function_row, function_tail, at_optional_items,
        at_optional_body, at_optional_name, at_optional, at_name, at_body, at_child, at_items,
        join_eq, ordinary_eq, boundary_eq, method_eq, Std.bind_ok, WP.spec_ok, row_body]
    case' SimpleArrow =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      simp only [view_row, view_join, h.optional ha, h.child hb, h.child hc, h.body_view h_d]
    case' ParenArrow =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
      cases rf
      simp only [view_row, view_join, h.optional ha, h.optional_items hb, h.items hc, h.optional h_d, h.child he, h.body_view hf]
    case' GetAccessor =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      cases e <;>
        simp only [optional_present he, view_row, view_method, view_join, h.name_view ha, h.optional_items hb, h.items hc, h.optional h_d, h.optional_body he]
    case' SetAccessor =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      cases e <;>
        simp only [optional_present he, view_row, view_method, view_join, h.name_view ha, h.optional_items hb, h.items hc, h.optional h_d, h.optional_body he]
    case' FunctionDeclaration =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      cases e <;>
        simp only [optional_present he, view_row, view_method, view_join, h.optional_name ha, h.optional_items hb, h.items hc, h.optional h_d, h.optional_body he]
    case' FunctionExpression =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_join, h.optional_name ha, h.optional_items hb, h.items hc, h.optional h_d, h.body_view he]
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
    all_goals
      erw [inspect_mk]
      simp [Full.Fields.childRoles, fields_append, fields_cons, fields_nil,
        Full.FileSignal.Flow.join_empty, optFlow, neutral_functionStar,
        neutral_objectQuestion, neutral_objectBang, neutral_objectEqual]
      try simp only [fields_optional]
      repeat' first | erw [optional_many _ _ _ _ rfl] | erw [fields_many _ _ _ _ rfl]
      simp [Full.FileSignal.Flow.empty_join,
        neutral_functionModifiers, single_modifier, arrow_parameter, optFlow,
        Full.Node.acceptsAwait, Full.Node.kind, Full.Node.childRoles,
        Full.Fields.childRoles, List.any_append, List.any_map, Function.comp_def, none_found]
      rfl
  next => contradiction

theorem inspect_function {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .function) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  cases mode : fnCase n.kind with
  | method => exact inspect_fn_method h hd group mode
  | other => exact inspect_fn_other h hd group mode

end seedbed_typescript.parser.full.file_module
