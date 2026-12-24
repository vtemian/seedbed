import Proofs.TypeScript.Parser.FullFileReadSelected
import Spec.TypeScript.Full.FileOperationRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_operation

open Spec.TypeScript

def Reparse.choice : Reparse → Alternative .reparse_module
  | .Retain => ⟨"retain", by decide⟩
  | .Replace => ⟨"replace", by decide⟩

theorem parse_reparse_module_spec (src : Slice U8) (selected : file_reparse.Selected)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : selected.Valid (specSource src) kind f)
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f) :
    parse_reparse_module selected ⦃ result =>
      Full.reparseBody.run kind.spec (specSource src) = result.map Reparse.choice ⦄ := by
  rw [parse_reparse_module, valid.first_replaced_spec, Std.bind_ok, Full.reparseBody_run parsed]
  cases (if Full.needsReparse f.first then f.first.head?.map fun e => e.mark.candidate
    else none) with
  | none => exact (WP.spec_ok _).mpr rfl
  | some b => cases b <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.parser.full.file_operation
