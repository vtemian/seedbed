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

end Spec.TypeScript.Full
