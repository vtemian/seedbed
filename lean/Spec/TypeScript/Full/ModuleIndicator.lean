import Spec.TypeScript.Full.Traversal
import Spec.TypeScript.Lexical.Replay
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Full

def Node.isImportMeta (src : Source) : Node → Bool
  | .mk _ .metaProperty fields _ =>
    let .token keyword _ (.child name .nil) := fields
    keyword == .kwImport && name.kind == .identifier &&
      replayName src name.span.start name.span.stop == some (Initial.ascii "meta")
  | _ => false

theorem Node.isImportMeta_iff {src : Source} {name : Node} {units : List IdentifierUnit}
    (span : Span) (flags : Flags) (h : Spells src name.span.start name.span.stop units) :
    isImportMeta src (.mk span .metaProperty (.token .kwImport (by decide) (.child name .nil)) flags) =
      true ↔ name.kind = .identifier ∧ units.map IdentifierUnit.value = Initial.ascii "meta" := by
  simp [isImportMeta, h.replayName]

def moduleIndicator (src : Source) (explicit : Node → Bool) (statements : List Node) : Option Node :=
  match statements.find? explicit with
  | some stmt => some stmt
  | none => (statements.flatMap Node.preorder).find? (Node.isImportMeta src)

def hasExportModifier (mods : Option (Initial.Items Node)) : Bool :=
  mods.any fun ms => ms.values.any fun n => n.kind == .exportKeyword

def Node.explicitModule : Node → Bool
  | .mk _ .importDeclaration _ _
  | .mk _ .exportDeclaration _ _
  | .mk _ .exportAssignment _ _ => true
  | .mk _ .importEqualsDeclaration (.optionalMany mods (.child _ (.flag _ (.child target .nil)))) _ =>
    hasExportModifier mods || target.kind == .externalModuleReference
  | .mk _ .variableStatement (.optionalMany mods _) _
  | .mk _ .functionDeclaration (.optionalMany mods _) _
  | .mk _ .classDeclaration (.optionalMany mods _) _
  | .mk _ .typeAliasDeclaration (.optionalMany mods _) _
  | .mk _ .interfaceDeclaration (.optionalMany mods _) _
  | .mk _ .enumDeclaration (.optionalMany mods _) _
  | .mk _ .moduleDeclaration (.optionalMany mods _) _ => hasExportModifier mods
  | _ => false

def fileModuleIndicator (src : Source) (statements : List Node) : Option Node :=
  moduleIndicator src Node.explicitModule statements

theorem explicitModule_class (span : Span) (mods : Option (Initial.Items Node))
    (fs : Fields Node Kind.classDeclaration.layout.tail) (flags : Flags) :
    (Node.mk span .classDeclaration (.optionalMany mods fs) flags).explicitModule = true ↔
      ∃ ms, mods = some ms ∧ ∃ n ∈ ms.values, n.kind = .exportKeyword := by
  change hasExportModifier mods = true ↔ _
  cases mods <;> simp [hasExportModifier]

theorem explicitModule_importEquals (span : Span) (mods : Option (Initial.Items Node))
    (name target : Node) (typed : Bool) (flags : Flags) :
    (Node.mk span .importEqualsDeclaration
      (.optionalMany mods (.child name (.flag typed (.child target .nil)))) flags).explicitModule = true ↔
      (∃ ms, mods = some ms ∧ ∃ n ∈ ms.values, n.kind = .exportKeyword) ∨
        target.kind = .externalModuleReference := by
  change (hasExportModifier mods || target.kind == .externalModuleReference) = true ↔ _
  cases mods <;> simp [hasExportModifier]

variable {src : Source} {explicit : Node → Bool} {statements : List Node} {node : Node}

theorem moduleIndicator_explicit (h : statements.find? explicit = some node) :
    moduleIndicator src explicit statements = some node := by
  rw [moduleIndicator, h]

def FirstMatch (p : Node → Bool) (nodes : List Node) (n : Node) : Prop :=
  p n = true ∧ ∃ before after, nodes = before ++ n :: after ∧ ∀ x ∈ before, p x = false

private theorem noExplicit :
    (∀ s ∈ statements, explicit s = false) ↔ statements.find? explicit = none := by simp

theorem moduleIndicator_some :
    moduleIndicator src explicit statements = some node ↔
      FirstMatch explicit statements node ∨
      (∀ s ∈ statements, explicit s = false) ∧
        FirstMatch (Node.isImportMeta src) (statements.flatMap Node.preorder) node := by
  have first (p : Node → Bool) (nodes : List Node) :
      FirstMatch p nodes node ↔ nodes.find? p = some node := by
    simp [FirstMatch, List.find?_eq_some_iff_append]
  rw [first, first, noExplicit, moduleIndicator]
  cases statements.find? explicit <;> simp

theorem moduleIndicator_none :
    moduleIndicator src explicit statements = none ↔
      (∀ s ∈ statements, explicit s = false) ∧
      (∀ s ∈ statements, ∀ n ∈ s.preorder, Node.isImportMeta src n = false) := by
  rw [noExplicit, moduleIndicator]
  cases statements.find? explicit <;> simp

theorem fileModuleIndicator_some :
    fileModuleIndicator src statements = some node ↔
      FirstMatch Node.explicitModule statements node ∨
      (∀ s ∈ statements, s.explicitModule = false) ∧
        FirstMatch (Node.isImportMeta src) (statements.flatMap Node.preorder) node :=
  moduleIndicator_some

end Spec.TypeScript.Full
