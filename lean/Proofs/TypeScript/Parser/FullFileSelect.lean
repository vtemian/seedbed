import Proofs.TypeScript.Parser.FullFileRebuild
import Proofs.TypeScript.Parser.FullFileRetain
import Proofs.TypeScript.Parser.FullFileModule
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

private theorem needs_reparse_eq (k : file.FileKind) (i : Option full.NodeId) (possible : Bool) :
    needs_reparse k i possible = ok (k.spec.reparseAwait i.isSome possible) := by
  simp only [needs_reparse, file.ambient_eq, Std.bind_ok, FileKind.reparseAwait]
  cases k.spec.ambient <;> cases i <;> cases possible <;> rfl

def decision {src : Source} {kind : Spec.TypeScript.FileKind}
    (xs : Full.FirstRows src kind) : Option (Option Bool) :=
  if Full.needsReparse xs then some (xs.head?.map fun e => e.mark.candidate) else none

theorem select_spec (src : Slice U8) (first : file.FirstPass) (depth : Usize)
    (h32 : U32.max < Usize.max) {xs : Full.FirstRows (specSource src) first.kind.spec}
    (h : first.Valid (specSource src) xs) :
    select src first depth ⦃ r => Answer (specSource src) first.kind first.state
      first.entries.val depth.val (decision xs) []
      (Full.selectionRows (Full.needsReparse xs) 0 (Nat.zero_le _) (Full.firstCursor xs)) r ⦄ := by
  rw [select]
  step with file_module.select_first_spec src first h as ⟨picked, valid⟩
  rw [needs_reparse_eq, valid.needsReparse, Std.bind_ok, Full.firstCursor, decision]
  cases again : Full.needsReparse xs with
  | false => exact retain_spec h depth.val
  | true =>
    rw [Full.needsReparse, FileKind.reparseAwait_iff] at again
    have regular := again.2.2
    let plan : Plan := ⟨first.kind, depth, first.entries, picked.candidates, first.state.log⟩
    have built := rebuild_spec src first.state plan xs h32 regular rfl h.log h.mode h.entries
      valid.candidates (Full.firstPath_of_success _ h.read)
    have flag : plan.candidates.val.head? = xs.head?.map (fun e => e.mark.candidate) := by
      simp [plan, valid.candidates]
    rw [flag] at built
    simp only [↓reduceIte, trace.Trace.empty, Std.bind_ok]
    exact built

end seedbed_typescript.parser.full.file_reparse
