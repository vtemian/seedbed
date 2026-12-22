import Spec.TypeScript.Full.ImportHints
import Spec.TypeScript.Full.PragmaFile
import Spec.TypeScript.Full.SelectionReplay
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript.Full

open Initial (Derivation Failure)

structure SourceFile (src : Source) (kind : FileKind) where
  first : List (FirstElement src kind)
  original : firstPass src kind 0 (Nat.zero_le _) = .ok first
  selected : Selected (needsReparse first) 0 (firstCursor first)
  selection : selectPass (needsReparse first) 0 (Nat.zero_le _) (firstCursor first) = .ok selected

variable {src : Source} {kind : FileKind}

def SourceFile.statements (f : SourceFile src kind) : List Node :=
  f.selected.items.map FileElement.node

def SourceFile.indicator (f : SourceFile src kind) : Option Node :=
  fileModuleIndicator src f.statements

def SourceFile.eof (f : SourceFile src kind) : Node :=
  .mk f.selected.eof.span .endOfFileToken .nil { ambient := kind.ambient }

def SourceFile.tree (f : SourceFile src kind) : Node :=
  let hints := sourceHints f.first
  let flags : Flags :=
    { ambient := kind.ambient
      possiblyContainsDynamicImport := hints.dynamic
      possiblyContainsImportMeta := hints.importMeta }
  let list : Initial.Items Node := ⟨⟨0, f.selected.stop⟩, f.statements, false⟩
  .mk ⟨0, src.length⟩ .sourceFile (.many list (.child f.eof .nil)) flags

def SourceFile.trace (f : SourceFile src kind) : Derivation :=
  let stop := f.selected.stop
  { tokens := f.selected.items.flatMap (fun e => e.trace.tokens) ++ [f.selected.eof]
    marks := ⟨.file, "elements", 0, stop⟩ :: ⟨.statement_list, "items", 0, stop⟩ ::
      f.selected.items.flatMap (fun e => e.trace.marks) }

theorem SourceFile.children (f : SourceFile src kind) :
    f.tree.children = f.selected.items.map FileElement.node ++ [f.eof] := rfl

theorem SourceFile.reachable (f : SourceFile src kind) (n : Node) :
    n ∈ f.tree.preorder ↔ n = f.tree ∨
      (∃ e ∈ f.selected.items, n ∈ e.node.preorder) ∨ n = f.eof := by
  rw [Node.preorder_eq, f.children]
  have he : f.eof.preorder = [f.eof] := by rw [Node.preorder_eq]; rfl
  simp [he, List.flatMap_map]

theorem SourceFile.replay (f : SourceFile src kind) :
    Initial.replay src 0 (f.trace.tokens.map Token.goal) kind.mode = some f.trace.tokens :=
  f.selected.replay

theorem SourceFile.rebuild (f : SourceFile src kind) :
    Spec.TypeScript.rebuild src f.trace.tokens = src :=
  f.selected.rebuild

def readSourceFile (src : Source) (kind : FileKind) : Except Failure (SourceFile src kind) :=
  match validateUtf8 src 0 with
  | some d => .error (.lexical d)
  | none =>
    match h : firstPass src kind 0 (Nat.zero_le _) with
    | .error reason => .error reason
    | .ok first =>
      match hs : selectPass (needsReparse first) 0 (Nat.zero_le _) (firstCursor first) with
      | .error reason => .error reason
      | .ok selected => .ok ⟨first, h, selected, hs⟩

abbrev FileError := Sum Failure PragmaIssue

def parseFile (src : Source) (kind : FileKind) : Except FileError (SourceFile src kind) :=
  match readSourceFile src kind with
  | .error reason => .error (.inl reason)
  | .ok result =>
    match pragmaIssues (filePragmas src) with
    | issue :: _ => .error (.inr issue)
    | [] => .ok result

theorem parseFile_success {f : SourceFile src kind} :
    parseFile src kind = .ok f ↔
      readSourceFile src kind = .ok f ∧ pragmaIssues (filePragmas src) = [] := by
  cases h : readSourceFile src kind <;> cases hp : pragmaIssues (filePragmas src) <;>
    simp [parseFile, h, hp]

theorem parseFile_directive {issue : PragmaIssue} :
    parseFile src kind = .error (.inr issue) ↔
      (∃ f, readSourceFile src kind = .ok f) ∧ (pragmaIssues (filePragmas src)).head? = some issue := by
  cases h : readSourceFile src kind <;> cases hp : pragmaIssues (filePragmas src) <;>
    simp [parseFile, h, hp]

end Spec.TypeScript.Full
