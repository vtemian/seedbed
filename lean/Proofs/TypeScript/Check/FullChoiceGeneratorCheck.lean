import Proofs.TypeScript.Check.FullChoiceGeneratorCheckBody
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generator_check

open Spec.TypeScript parser.full parser.full.check_stack parser.full.check_view

theorem check_generator_check_spec : ∀ {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (_ : file.Valid (specSource src) kind f) {h : check_stack.Handle} {n : Full.Node}
    (_ : check_view.At (specSource src) file h n)
    {info : check_view.Header} (_ : check_view.HeaderRel info n)
    {s : check_stack.Stack} {fs : List Full.CheckCursor.Frame}
    (_ : (check_view.projection (specSource src) file).Path s fs),
    (do let method ← check.method_check.check_method_check src file h info s; check.generator_check.check_generator_check file h info s method) ⦃ r => check_stack.AllHits r
      (Full.ChoiceGeneratorCheck.group.entries.filterMap
        (Full.SyntaxCheck.issue f.env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  intro src file kind f valid h n incoming info hdr s fs path
  apply WP.spec_mono (check_generator_check_using valid incoming hdr path)
  exact fun _ report => Reports.exact_hits Full.ChoiceGeneratorCheck.registered report

theorem fold_spec
    {src : Slice U8} {file : source_file.SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    Implements f.env ⟨n, Full.CheckCursor.path fs⟩ Full.ChoiceGeneratorCheck.group.entries (fun best => do
      let hit ← (do let method ← check.method_check.check_method_check src file h info s; check.generator_check.check_generator_check file h info s method)
      check_stack.earlier best hit) := by
  intro best answer prior
  exact Reports.implements Full.ChoiceGeneratorCheck.registered (check_generator_check_using valid incoming hdr path) prior

end seedbed_typescript.check.generator_check
