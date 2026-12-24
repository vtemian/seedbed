import Spec.TypeScript.Full.FileModifierFlow

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

theorem inspect_member {n : Node} (src : Source) (ms : Items Node)
    (bare : bareMember n = true) :
    inspect src (applyMemberModifiers ms n) =
      withModifiers (many src ms.values) (inspect src n) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try contradiction
  all_goals
    cases fs with
    | optionalMany old rest =>
      cases old <;> try contradiction
      simp only [applyMemberModifiers]
      erw [inspect_mk, inspect_mk]
      simp (disch := rfl) [Kind.layout, Fields.childRoles, Node.childRoles, Node.acceptsAwait,
        Node.identifierIs, Node.isImportMeta, parameterTail, assemble, tag, withModifiers,
        fields_append, fields_nil, fields_many, Flow.join, Flow.empty_join, List.any_append,
        List.any_map, Function.comp_def, distribute_accepts] <;> rfl

theorem inspect_class {n : Node} (src : Source) (ms : Items Node) (safe : modifierKinds ms.values = true)
    (bare : bareClassElement n = true) :
    inspect src (applyClassModifiers ms n) =
      withModifiers (many src ms.values) (inspect src n) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try contradiction
  all_goals
    cases fs with
    | optionalMany old rest =>
      cases old <;> try contradiction
      simp only [applyClassModifiers, applyMemberModifiers]
      erw [inspect_mk, inspect_mk]
      simp (disch := rfl) [Kind.layout, Fields.childRoles, Node.childRoles, Node.acceptsAwait,
        Node.identifierIs, Node.isImportMeta, parameterTail, assemble, tag, withModifiers,
        fields_append, fields_nil, fields_many, Flow.join, Flow.empty_join, List.any_append,
        List.any_map, Function.comp_def, distribute_accepts, many_named src ms safe] <;> rfl

theorem inspect_modified {n : Node} (src : Source) (ms : Items Node) (amb : Bool)
    (safe : modifierKinds ms.values = true)
    (bare : bareDeclaration n = true) :
    inspect src (declarationModifiers (styledModifiers ms amb) n) =
      withDeclaration (withModifiers (many src ms.values) (inspect src n))
        (ms.values.any (fun n => n.kind == .declareKeyword))
        (ms.values.any (fun n => n.kind == .exportKeyword)) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try contradiction
  all_goals
    cases fs with
    | optionalMany old rest =>
      cases old <;> try contradiction
      simp only [declarationModifiers]
      erw [inspect_mk, inspect_mk]
      simp (disch := rfl) [Kind.layout, Fields.childRoles, Node.childRoles, Node.acceptsAwait,
        Node.identifierIs, Node.isImportMeta, parameterTail, assemble, tag, withModifiers,
        fields_append, fields_nil, fields_many, Flow.join, Flow.empty_join, List.any_append,
        List.any_map, Function.comp_def, distribute_accepts, many_styled src ms safe, any_styled, importEquals_explicit,
        withDeclaration, Node.explicitModule, hasExportModifier, Bool.or_comm, Bool.or_assoc,
        Bool.and_assoc] <;>
        first | rfl | (split <;> simp_all [Bool.and_assoc, Bool.and_comm])
end FileSignal

end Spec.TypeScript.Full
