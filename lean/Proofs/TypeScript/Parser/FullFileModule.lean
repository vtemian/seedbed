import Proofs.TypeScript.Parser.FullSignalIndicator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript

theorem select_spec (src : Slice U8) (s : full.Parser) (entries : Slice file.FirstElement)
    {kind : Spec.TypeScript.FileKind} {first : List (Full.FirstElement (specSource src) kind)}
    (h : file.Entries (specSource src) s entries.val first) :
    select src s entries ⦃ x => x.Valid s first ⦄ := by
  unfold select
  step with scan_spec inspect_spec inspect_total src s as ⟨t, seen⟩
  step with choose_spec entries seen h as ⟨a, picked⟩
  rw [first_eq, Std.bind_ok, WP.spec_ok]
  exact finish_choice a picked

theorem select_first_spec (src : Slice U8) (x : file.FirstPass)
    {first : Full.FirstRows (specSource src) x.kind.spec}
    (h : x.Valid (specSource src) first) :
    select src x.state (alloc.vec.Vec.deref x.entries) ⦃ r => r.Valid x.state first ⦄ :=
  select_spec src x.state (alloc.vec.Vec.deref x.entries)
    (by simpa [alloc.vec.Vec.deref] using h.entries)

theorem Selection.Valid.needsReparse {src : Source} {s : Parser} {r : Selection}
    {kind : Spec.TypeScript.FileKind} {first : Full.FirstRows src kind} (h : r.Valid s first) :
    kind.reparseAwait r.indicator.isSome r.possible = Full.needsReparse first := by
  rw [h.isSome, h.possible]
  rfl

end seedbed_typescript.parser.full.file_module
