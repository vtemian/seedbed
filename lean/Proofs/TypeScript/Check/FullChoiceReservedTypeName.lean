import Proofs.TypeScript.Check.FullChoiceReservedTypeNameBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.reserved_type_name

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view

theorem check_reserved_type_name_spec : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    check.reserved_type_name.check_reserved_type_name src file h info s ⦃ r => check_stack.AllHits r
      (Full.ChoiceReservedTypeName.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  intro src file kind f valid h n incoming info hdr s fs path
  apply WP.spec_mono (check_reserved_type_name_using valid incoming hdr path)
  exact fun _ report => Reports.exact_hits Full.ChoiceReservedTypeName.registered report

theorem fold_spec
    {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    Implements f.env ⟨n, Full.CheckCursor.path fs⟩ Full.ChoiceReservedTypeName.group.entries (fun best => do
      let hit ← check.reserved_type_name.check_reserved_type_name src file h info s
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements Full.ChoiceReservedTypeName.registered (check_reserved_type_name_using valid incoming hdr path) prior

end seedbed_typescript.check.reserved_type_name
