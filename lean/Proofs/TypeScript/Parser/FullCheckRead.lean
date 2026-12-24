import Proofs.TypeScript.Parser.FullCheckActive
import Proofs.TypeScript.Parser.FullSourceFile
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript
open check_stack source_file

abbrev ReadOutput := core.result.Result SourceFile Error

def Outcome {src : Source} {kind : file.FileKind} (limit : Nat) (x : SourceFile)
    (f : Full.SourceFile src kind.spec) : ReadOutput → Prop
  | .Ok y => y = x ∧ Full.parseCheckedActive Full.MethodCheck.active src kind.spec = .ok f
  | .Err (.Violation issue) => ∃ i, issue.Rel i ∧
      Full.parseCheckedActive Full.MethodCheck.active src kind.spec = .error (.inr i)
  | .Err .Capacity => ∃ v ∈ f.tree.visits [], limit < v.path.length
  | .Err (.File _) => False

def ReadPost (src : Slice U8) (kind : file.FileKind) (depth limit : Usize)
    (answer : ReadOutput) : Prop :=
  ∃ raw, parse_source_file src kind depth = ok raw ∧
    SourcePost (specSource src) kind depth.val raw ∧
    match raw with
    | .Err error => answer = .Err (.File error)
    | .Ok x => ∃ f, Full.parseFile (specSource src) kind.spec = .ok f ∧
        x.Valid (specSource src) kind f ∧ Outcome (kind := kind) limit.val x f answer

theorem full_check_read_spec (src : Slice U8) (kind : file.FileKind) (depth limit : Usize)
    (h32 : U32.max < Usize.max) :
    read src kind depth limit ⦃ r => ReadPost src kind depth limit r ⦄ := by
  obtain ⟨raw, eq, post⟩ := parser.file.result_of_spec (parse_source_file_spec src kind depth h32)
  rw [read, eq, Std.bind_ok]
  cases raw with
  | Err error => exact (WP.spec_ok _).mpr ⟨.Err error, eq, post, rfl⟩
  | Ok x =>
    obtain ⟨f, parsed, valid, _⟩ := post
    apply WP.spec_bind (full_check_run_spec src x limit parsed valid)
    rintro (best | ⟨⟩) good
    · cases best with
      | none =>
        exact (WP.spec_ok _).mpr
          ⟨.Ok x, eq, valid.accept parsed, f, parsed, valid, rfl, good⟩
      | some issue =>
        exact (WP.spec_ok _).mpr ⟨.Ok x, eq, valid.accept parsed, f, parsed, valid, good⟩
    · exact (WP.spec_ok _).mpr ⟨.Ok x, eq, valid.accept parsed, f, parsed, valid, good⟩

end seedbed_typescript.parser.full.checked
