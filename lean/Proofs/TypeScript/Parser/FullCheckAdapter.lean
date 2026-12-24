import Proofs.TypeScript.Parser.FullCheckSource
import Proofs.TypeScript.Parser.FullCheckJoined
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full

open Spec.TypeScript

namespace check_stack

def Generates (ops : Operations) (limit : Usize) (result : Result Reply) : Prop :=
  ∃ loop, Unroll ops limit loop ∧ result = start loop

theorem walk_generates {V : Type} (impl : View V) (x : V) (limit : Usize) :
    Generates ⟨impl.next x, impl.visit x⟩ limit (walk impl x limit) := by
  refine ⟨resume impl x limit, ?_, rfl⟩
  intro task frames best
  rw [resume, resume_loop.eq_def]
  cases task with
  | Enter => rfl
  | Next parent c =>
    simp only [advance]
    congr 1
    funext edge
    cases edge with
    | some => rfl
    | none =>
      simp only
      congr 1
      funext top
      rcases top with ⟨_ | _, _⟩ <;> rfl

end check_stack

namespace checked

open check_stack source_file

theorem run_generates (src : Slice U8) (x : SourceFile) (limit : Usize) :
    Generates (grouped src x) limit (run src x limit) := by
  rw [run, Suite.new, Std.bind_ok]
  exact walk_generates Suite.Insts.Seedbed_typescriptParserFullCheck_stackView ⟨src, x⟩ limit

theorem run_using (src : Slice U8) (x : SourceFile) (limit : Usize)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (all : check_view.Complete (specSource src) x)
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f)
    (valid : x.Valid (specSource src) kind f) :
    run src x limit ⦃ r => CheckedPost limit.val f
      (Full.parseCheckedActive Full.FlowCheck.active (specSource src) kind.spec) r ⦄ := by
  obtain ⟨loop, unroll, eq⟩ := run_generates src x limit
  rw [eq]
  exact active_spec unroll (group_sound all f.env rfl (congrArg file.FileKind.spec valid.fileKind)
    valid.external_eq)
    parsed (check_view.root valid)

end checked

end seedbed_typescript.parser.full
