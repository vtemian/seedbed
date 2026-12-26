import Proofs.TypeScript.Check.FullChoiceImportClauseCheckBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.import_clause_check

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view

theorem check_import_clause_check_spec : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.import_clause_check.check_import_clause_check src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceImportClauseCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  intro src file kind f valid h n incoming info hdr s fs path
  apply WP.spec_mono (check_import_clause_check_using valid incoming hdr path)
  exact fun _ report => Reports.exact_hits Full.ChoiceImportClauseCheck.registered report

theorem fold_spec
    {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    Implements f.env ⟨n, Full.CheckCursor.path fs⟩ Full.ChoiceImportClauseCheck.group.entries (fun best => do
      let hit ← check.import_clause_check.check_import_clause_check src file h info s
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements Full.ChoiceImportClauseCheck.registered (check_import_clause_check_using valid incoming hdr path) prior

end seedbed_typescript.check.import_clause_check
