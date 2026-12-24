import Proofs.TypeScript.Parser.FullSignalSynth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem no_matches {α : Type} (xs : List α) : (xs.any fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem inspect_statement {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .statement) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, blocked_eq, module_row, parts, at_optional_items, at_optional_name,
        at_optional, at_name, at_child, at_items, join_eq, ordinary_eq, direct_eq, declaration_eq,
        declared_eq, Std.bind_ok, WP.spec_ok]
    case' EnumDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.child ha, h.items hb]
    case' IfStatement =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_join, h.child ha, h.child hb, h.optional hc]
    case' ForStatement =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_join, h.optional ha, h.optional hb, h.optional hc, h.child h_d]
    case' ForInStatement | ForOfStatement | BinaryExpression =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_join, h.child ha, h.child hb, h.child hc]
    case' TryStatement =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_join, h.child ha, h.optional hb, h.optional hc]
    case' ConditionalExpression =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_join, h.child ha, h.child hb, h.child hc, h.child h_d, h.child he]
    case' TypeAliasDeclaration | JsxOpeningElement | JsxSelfClosingElement =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_freeze, view_join, h.child ha, h.optional_items hb, h.child hc]
    case' VariableStatement =>
      obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.child ha]
    case' ExportAssignment =>
      obtain ⟨_, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, view_freeze, h.child ha]
    case' VariableDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_join, h.name_view ha, h.optional hb, h.optional hc, h.optional h_d]
    case' BindingElement =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_join, h.optional ha, h.optional_name hb, h.name_view hc, h.optional h_d]
    case' InterfaceDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_freeze, view_join, h.child ha, h.optional_items hb, h.optional_items hc, h.items h_d]
    case' ClassDeclaration =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_join, h.optional_name hb, h.optional_items hc, h.optional_items h_d, h.items he]
    case' ClassExpression =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_join, h.optional_items ha, h.optional_name hb, h.optional_items hc, h.optional_items h_d, h.items he]
    case' ExportDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_freeze, view_join, h.optional ha, h.optional hb, h.optional hc]
    case' ExternalModuleReference i _ =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      change (external ctx.await_context (lookup t i).useChild).view out = _
      simp only [external, view_row, view_freeze, h.child ha]
    case' ImportDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_freeze, view_join, h.optional ha, h.child hb, h.optional hc]
    case' JsxElement | JsxFragment =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_join, h.child ha, h.items hb, h.child hc]
    case' ModuleDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.child ha, h.optional hb]
    case' PropertyDeclaration =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      simp only [view_row, view_join, h.name_view ha, h.optional hb, h.optional hc, h.optional h_d]
    all_goals
      erw [inspect_mk]
      simp [Full.Fields.childRoles, fields_append, fields_cons, fields_nil,
        Full.FileSignal.Flow.join_empty, optFlow]
      repeat' first
        | erw [neutral_objectQuestion]
        | erw [neutral_loopAwait]
        | erw [optional_many _ _ _ _ rfl]
        | erw [fields_optional]
        | erw [fields_many _ _ _ _ rfl]
      first
      | rfl
      | simp [Full.Node.acceptsAwait, Full.Node.kind, Full.Node.childRoles,
          Full.Fields.childRoles, List.any_append, List.any_map, Function.comp_def, no_matches]
        rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
