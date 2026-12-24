import Proofs.TypeScript.Parser.FullSignalSynth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

theorem inspect_plain {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .plain) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, at_optional, at_name, at_child, at_items, join_eq, ordinary_eq,
        Std.bind_ok, WP.spec_ok]
    case' ImportAttribute | TemplateSpan | TypeAssertionExpression | WithStatement | LabeledStatement =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.child ha, h.child hb]
    case' WhileStatement | DoStatement | SwitchStatement | AsExpression | SatisfiesExpression =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.child ha, h.child hb]
    case' JsxNamespacedName | ElementAccessExpression =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.child ha, h.child hb]
    case' ImportAttributes | CaseBlock | DefaultClause | Block | ArrayLiteralExpression =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.items ha]
    case' ObjectLiteralExpression | ArrayBindingPattern | ObjectBindingPattern | VariableDeclarationList | HeritageClause =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.items ha]
    case' JsxAttributes | ModuleBlock =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.items ha]
    case' EnumMember | JsxAttribute =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.child ha, h.optional hb]
    case' TemplateExpression | CaseClause | ExpressionWithTypeArguments =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.child ha, h.items hb]
    case' AwaitExpression | DeleteExpression | TypeOfExpression | VoidExpression | ThrowStatement =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.child ha]
    case' ExpressionStatement | SpreadElement | SpreadAssignment | ComputedPropertyName | ParenthesizedExpression =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.child ha]
    case' NonNullExpression | HeritageBase | JsxClosingElement | Decorator | ClassStaticBlockDeclaration =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.child ha]
    case' JsxSpreadAttribute =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.child ha]
    case' ReturnStatement | BreakStatement | ContinueStatement =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hd
      simp only [view_row, h.optional ha]
    case' CatchClause =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.optional ha, h.child hb]
    case' YieldExpression | JsxExpression =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.optional ha, h.optional hb]
    case' QualifiedName | PropertyAccessExpression =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      simp only [view_row, view_join, h.child ha, h.name_view hb]
    all_goals
      erw [inspect_mk]
      simp (disch := rfl) [Full.Kind.layout, Full.Fields.childRoles, fields_append, fields_cons,
        fields_optional, optional_many, fields_many, fields_nil, Full.FileSignal.Flow.join_empty,
        Full.FileSignal.Flow.empty_join, optFlow] <;> rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
