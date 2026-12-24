import Proofs.TypeScript.Parser.FullSignalSynth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

theorem inspect_typed {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .typed) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, typed_children, signature, at_optional_items, at_optional, at_child, at_items, join_eq,
        imported_eq, blocked_eq, Std.bind_ok, WP.spec_ok]
    case' ImportType =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_freeze, view_imported, view_join, h.child ha,
        h.optional hb, h.optional hc, h.optional_items h_d]
    case' MappedType =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp re
      simp only [view_row, view_freeze, view_join, h.optional ha, h.child hb, h.optional hc, h.optional h_d, h.optional he, h.items hf]
    case' TypePredicate =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
      simp only [view_row, view_freeze, view_join, h.optional ha, h.child hb, h.optional hc]
    case' JsDocFunctionType =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.items ha, h.optional hb]
    case' TypeReference | TypeQuery =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.child ha, h.optional_items hb]
    case' TypeOperator | LiteralType | ArrayType | JsDocNullableType | OptionalType =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, view_freeze, h.child ha]
    case' JsDocVariadicType | JsDocOptionalType | RestType | JsDocNonNullableType | InferType | ParenthesizedType | NamespaceImport =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, view_freeze, h.child ha]
    case' NamespaceExport | NamespaceExportDeclaration =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, view_freeze, h.child ha]
    case' TemplateLiteralType =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.child ha, h.items hb]
    case' TemplateLiteralTypeSpan | IndexedAccessType =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.child ha, h.child hb]
    case' NamedTupleMember =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_freeze, view_join, h.optional ha, h.child hb, h.optional hc, h.child h_d]
    case' ConditionalType =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp rc
      simp only [view_row, view_freeze, view_join, h.child ha, h.child hb, h.child hc, h.child h_d]
    case' IndexSignature =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      cases rb
      simp only [view_row, view_freeze, view_join, h.items ha, h.optional hb]
    case' CallSignature | ConstructSignature =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      cases rc
      simp only [view_row, view_freeze, view_join, h.optional_items ha, h.items hb, h.optional hc]
    case' FunctionType =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      cases rc
      simp only [view_row, view_freeze, view_join, h.optional_items ha, h.items hb, h.child hc]
    case' ConstructorType =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      simp only [view_row, view_freeze, view_join, h.optional ha, h.optional_items hb, h.items hc, h.child h_d]
    case' TupleType | IntersectionType | UnionType | TypeLiteral | NamedImports =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, view_freeze, h.items ha]
    case' NamedExports =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, view_freeze, h.items ha]
    case' MethodSignature =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_freeze, view_join, h.child ha, h.optional hb, h.optional_items hc, h.items h_d, h.optional he]
    case' PropertySignature =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      cases rd
      simp only [view_row, view_freeze, view_join, h.child ha, h.optional hb, h.optional hc, h.optional h_d]
    case' ImportSpecifier | ExportSpecifier =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.optional ha, h.child hb]
    case' ImportClause =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_freeze, view_join, h.optional ha, h.optional hb]
    case' TypeParameter =>
      obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
      obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
      obtain ⟨d, h_d, rd⟩ := Option.bind_eq_some_iff.mp rc
      obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rd
      cases re
      simp only [view_row, view_freeze, view_join, h.optional_items ha, h.child hb, h.optional hc, h.optional h_d, h.optional he]
    all_goals
      erw [inspect_mk]
      simp [Full.Fields.childRoles, fields_append, fields_cons, fields_optional,
        fields_nil, Full.FileSignal.Flow.join_empty, optFlow]
      repeat' first | erw [optional_many _ _ _ _ rfl] | erw [fields_many _ _ _ _ rfl]
      first | rfl | (erw [single_modifier]; rfl)
  next => contradiction

end seedbed_typescript.parser.full.file_module
