import Spec.TypeScript.Full.FileOperationRun

namespace Spec.TypeScript.Full

theorem source_operation_published : sourceBody ∈ fileBodies := by
  simp [fileBodies]

def sourceChoice (again : Bool) : Alternative .source_file :=
  if again then ⟨"reparsed", by decide⟩ else ⟨"single", by decide⟩

def sourceRoot (span : Span) (ambient : Bool) (hints : ImportHints)
    (statements : Initial.Items Node) (eof : Span) : Node :=
  let last : Node := .mk eof .endOfFileToken .nil { ambient }
  .mk span .sourceFile (.many statements (.child last .nil))
    { ambient, possiblyContainsDynamicImport := hints.dynamic,
      possiblyContainsImportMeta := hints.importMeta }

variable {src : Source} {kind : FileKind} {f : SourceFile src kind}

theorem sourceRoot_eq (f : SourceFile src kind) :
    sourceRoot ⟨0, src.length⟩ kind.ambient (sourceHints f.first)
      ⟨⟨0, f.selected.stop⟩, f.statements, false⟩ f.selected.eof.span = f.tree := rfl

theorem sourceBody_run (ok : parseFile src kind = .ok f) :
    sourceBody.run kind src = some (sourceChoice (needsReparse f.first)) := by
  change fileLabel kind src = _
  simp only [fileLabel, ok]
  cases needsReparse f.first <;> rfl

theorem sourceBody_error {issue : FileError} (bad : parseFile src kind = .error issue) :
    sourceBody.run kind src = none := by
  change fileLabel kind src = none
  simp [fileLabel, bad]

theorem sourceBody_selection (ok : parseFile src kind = .ok f) :
    (sourceBody.run kind src = some ⟨"reparsed", by decide⟩ ↔ needsReparse f.first = true) ∧
    (sourceBody.run kind src = some ⟨"single", by decide⟩ ↔ needsReparse f.first = false) := by
  rw [sourceBody_run ok]
  cases needsReparse f.first <;> simp [sourceChoice]
  · exact ⟨fun h => (by decide : "single" ≠ "reparsed")
      (congrArg Subtype.val (Option.some.inj h)), rfl⟩
  · exact ⟨rfl, fun h => (by decide : "reparsed" ≠ "single")
      (congrArg Subtype.val (Option.some.inj h))⟩

end Spec.TypeScript.Full
