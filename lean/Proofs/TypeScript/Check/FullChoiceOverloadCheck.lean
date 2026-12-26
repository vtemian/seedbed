import Proofs.TypeScript.Check.FullChoiceOverloadCheckBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.overload_check

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view

theorem check_overload_check_spec : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs)
    (entry : Option check_stack.Siblings) (_ : ∀ e, entry = some e → e.Valid src file),
    check.overload_check.check_overload_check src file h s entry ⦃ r => check_stack.AllHits r
      (Full.ChoiceOverloadCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  intro src file kind f valid h n incoming s fs path entry known
  apply WP.spec_mono (check_overload_check_using valid incoming path entry known)
  exact fun _ report => Reports.exact_hits Full.ChoiceOverloadCheck.registered report

theorem fold_spec
    {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs)
    (entry : Option check_stack.Siblings) (known : ∀ e, entry = some e → e.Valid src file) :
    Implements f.env ⟨n, Full.CheckCursor.path fs⟩ Full.ChoiceOverloadCheck.group.entries (fun best => do
      let hit ← check.overload_check.check_overload_check src file h s entry
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements Full.ChoiceOverloadCheck.registered (check_overload_check_using valid incoming path entry known) prior

end seedbed_typescript.check.overload_check
