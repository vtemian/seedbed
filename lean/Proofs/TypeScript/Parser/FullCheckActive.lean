import Proofs.TypeScript.Parser.FullCheckAdapter
import Proofs.TypeScript.Parser.FullCheckComplete
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

open Spec.TypeScript
open parser.full

theorem check.check_enum_member_check_spec {src : Source} {x : source_file.SourceFile}
    {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (valid : x.Valid src kind f) {h : check_stack.Handle} {n : Full.Node}
    (incoming : check_view.At src x h n) :
    check.check_enum_member_check x h ⦃ r => r.map specSpan = n.privateEnumName ⦄ :=
  check.check_enum_member_check_using (check_view.complete_file valid) incoming

theorem parser.full.checked.full_check_run_spec (src : Slice U8) (x : source_file.SourceFile) (limit : Usize)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f)
    (valid : x.Valid (specSource src) kind f) :
    checked.run src x limit ⦃ r => check_stack.CheckedPost limit.val f
      (Full.parseCheckedActive Full.EnumCheck.active (specSource src) kind.spec) r ⦄ :=
  checked.run_using src x limit (check_view.complete_file valid) parsed valid

theorem parser.full.checked.full_check_limit (src : Slice U8) (x : source_file.SourceFile)
    (limit : Usize) {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : x.Valid (specSource src) kind f) :
    checked.run src x limit ⦃ r =>
      (∃ best, r = .Ok best ∧ check_stack.Winner best (Full.checkActive Full.EnumCheck.active
        f.env f.tree)) ↔ ∀ v ∈ f.tree.visits [], v.path.length ≤ limit.val ⦄ := by
  obtain ⟨loop, unroll, eq⟩ := checked.run_generates src x limit
  rw [eq]
  have result := check_stack.walk_spec unroll
    (checked.sound (check_view.complete_file valid) f.env) (check_view.root valid)
  exact WP.spec_mono result fun _ post => post.bounded

end seedbed_typescript
