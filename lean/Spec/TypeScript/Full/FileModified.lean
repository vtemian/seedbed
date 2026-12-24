import Spec.TypeScript.Full.FileModifierFlow

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

private theorem mods_any_false (xs : List Node) : (xs.any fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem modifiers_field (src : Source) (k : Kind) (xs : List Node) :
    fields src k (xs.map (Prod.mk "modifiers")) = many src xs := by
  apply fields_many
  cases k <;> rfl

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
      simp [Fields.childRoles, Node.childRoles, Node.kind, Node.acceptsAwait,
        Node.identifierIs, Node.isImportMeta, Node.importHints, parameterTail, assemble, tag, withModifiers,
        fields_append, modifiers_field, Flow.join, ImportHints.merge, List.any_append,
        List.any_map, Function.comp_def, mods_any_false, distribute_accepts] <;>
        first | rfl | exact ⟨rfl, rfl⟩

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
      simp [Fields.childRoles, Node.childRoles, Node.kind, Node.acceptsAwait,
        Node.identifierIs, Node.isImportMeta, Node.importHints, parameterTail, assemble, tag, withModifiers,
        fields_append, modifiers_field, Flow.join, ImportHints.merge, List.any_append,
        List.any_map, Function.comp_def, mods_any_false, distribute_accepts, many_named src ms safe] <;>
        first | rfl | exact ⟨rfl, rfl⟩

private theorem explicit_modified {n : Node} (src : Source) (ms : Items Node)
    (bare : bareDeclaration n = true) :
    (declarationModifiers ms n).explicitModule =
      if decide (tag src n = .ambient) || decide (tag src n = .exportable)
      then n.explicitModule || hasExportModifier (some ms) else n.explicitModule := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try contradiction
  all_goals
    cases fs with
    | optionalMany old rest =>
      cases old <;> try contradiction
      first
      | rfl
      | simp only [declarationModifiers]
        erw [importEquals_explicit]
        rw [Bool.or_comm]
        cases rest with
        | child key fs =>
          cases fs with
          | flag typed tail =>
            cases tail with
            | child v rem => cases rem; rfl

theorem inspect_modified {n : Node} (src : Source) (ms : Items Node) (amb : Bool)
    (safe : modifierKinds ms.values = true)
    (bare : bareDeclaration n = true) :
    inspect src (declarationModifiers (styledModifiers ms amb) n) =
      withDeclaration (withModifiers (many src ms.values) (inspect src n))
        (ms.values.any (fun n => n.kind == .declareKeyword))
        (ms.values.any (fun n => n.kind == .exportKeyword)) := by
  have kinds := any_styled ms amb
  unfold Node.kind at kinds
  have explicit := explicit_modified src (styledModifiers ms amb) bare
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try contradiction
  all_goals
    cases fs with
    | optionalMany old rest =>
      cases old <;> try contradiction
      simp only [declarationModifiers] at explicit ⊢
      erw [inspect_mk, inspect_mk, explicit]
      simp [Fields.childRoles, Node.childRoles, Node.kind, Node.acceptsAwait,
        Node.identifierIs, Node.isImportMeta, Node.importHints, parameterTail, assemble, tag, withModifiers,
        fields_append, modifiers_field, Flow.join, ImportHints.merge, List.any_append,
        List.any_map, Function.comp_def, distribute_accepts, many_styled src ms safe,
        kinds, withDeclaration, hasExportModifier, mods_any_false, -List.any_eq_true] <;>
        try rfl
      all_goals
        cases hd : ms.values.any (fun n => n.kind == .declareKeyword) <;>
          unfold Node.kind at hd <;>
          simp [hd, Bool.and_assoc, -List.any_eq_true] <;> rfl

end FileSignal

end Spec.TypeScript.Full
