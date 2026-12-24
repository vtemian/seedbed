import Proofs.TypeScript.Parser.FullFileReadSelected
import Proofs.TypeScript.Parser.FullHintValue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_hints

open Spec.TypeScript

abbrev typeRun (src : Source) (d : Nat) (kind : Spec.TypeScript.FileKind) (pass : Full.FilePass)
    (pos : Nat) :=
  Initial.run Full.grammar src d .type_arguments ((pass.context kind).enter .typeProbe) pos

inductive Limit (src : Source) (depth : Nat) : dispatch.StageError → Prop where
  | exhausted {kind pass pos} : pos ≤ src.length →
      typeRun src depth kind pass pos = .fail .exhausted → Limit src depth (.Parse .Exhausted)
  | capacity (s : full.Parser) : s.log.Valid →
      (U32.max < s.nodes.val.length ∨ Usize.max ≤ s.log.slots.val.length) → Limit src depth (.Parse .TooLarge)

theorem Limit.resources {src : Source} {depth : Nat} {e : dispatch.StageError}
    (limited : Limit src depth e) :
    e = .Parse .Exhausted ∨ e = .Parse .TooLarge := by
  cases limited with
  | exhausted => exact .inl rfl
  | capacity => exact .inr rfl

theorem Limit.no_pending {src : Source} {depth : Nat} {e : dispatch.StageError}
    (limited : Limit src depth e) (target : rule.Rule) : e ≠ .Pending target := by
  rcases limited.resources with rfl | rfl <;> intro eq <;> cases eq

theorem Limit.enough {src : Source} {depth : Nat} {e : dispatch.StageError}
    (limited : Limit src depth e) (budget : Full.ranks.fuel src ≤ depth) :
    e = .Parse .TooLarge := by
  cases limited with
  | @exhausted kind pass pos bound refused =>
    have settled := Initial.Ranks.run_settled (ctx := (pass.context kind).enter .typeProbe) Full.grammar_checked
      (r := .type_arguments) rfl bound
      (Nat.lt_of_lt_of_le (Full.ranks.enough src pos .type_arguments) budget)
    unfold typeRun at refused
    rw [refused] at settled
    exact False.elim settled
  | capacity => rfl

def HintPost (src : Source) (d : Nat) (expected : Full.ImportHints) :
    core.result.Result Hints dispatch.StageError → Prop
  | .Ok got => got.view = expected
  | .Err e => Limit src d e

def ItemSpec : Prop :=
  ∀ (src : Slice U8) (batch : Batch) (x : file.FirstElement) (t : file_module.Table)
    (d : Usize) {s : Parser} {e : Full.FirstElement (specSource src) batch.kind.spec},
    U32.max < Usize.max → file_module.Scanned (specSource src) s t →
    batch.log.Valid → x.Valid (specSource src) {s with log := batch.log} e →
    hints src batch x t d ⦃ r => HintPost (specSource src) d.val e.item.hints r ⦄

private theorem hints_cons {src : Source} {kind : Spec.TypeScript.FileKind}
    (e : Full.FirstElement src kind) (rows : Full.FirstRows src kind) :
    Full.sourceHints (e :: rows) = e.item.hints.merge (Full.sourceHints rows) := by
  have eq := Full.sourceHints_append [e] rows
  have head : Full.sourceHints [e] = e.item.hints := by
    simp [Full.sourceHints, Full.ImportHints.merge]
  rw [head] at eq
  exact eq

private theorem fold_steps (one : ItemSpec) (src : Slice U8) (batch : Batch)
    (t : file_module.Table) (d : Usize) (acc : Hints) (i : Usize)
    {s : Parser} {rows : Full.FirstRows (specSource src) batch.kind.spec}
    (h32 : U32.max < Usize.max) (seen : file_module.Scanned (specSource src) s t)
    (log : batch.log.Valid)
    (entries : file.Entries (specSource src) {s with log := batch.log}
      (batch.entries.val.drop i.val) rows) :
    fold_loop src batch.kind batch.log batch.entries t d acc i ⦃ out =>
      HintPost (specSource src) d.val (acc.view.merge (Full.sourceHints rows)) out ⦄ := by
  unfold fold_loop
  dsimp only
  split
  · have hi : i.val < batch.entries.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at entries
    cases entries with
    | @cons _ e _ es hv tail =>
      step as ⟨x, hx⟩
      rw [hx]
      apply WP.spec_bind (one src batch _ t d (s := s) h32 seen log hv)
      intro result hit
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact hit
      | Ok found =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        change found.view = e.item.hints at hit
        rw [merge_eq, Std.bind_ok]
        step as ⟨j, hj⟩
        rw [← hj] at tail
        apply WP.spec_mono (fold_steps one src batch t d (acc.combine found) j (s := s)
          h32 seen log tail)
        intro r hr
        rwa [Hints.view_combine, hit, Full.ImportHints.merge_assoc, ← hints_cons] at hr
  · rw [List.drop_eq_nil_of_le (by scalar_tac)] at entries
    cases entries
    simp [WP.spec_ok, HintPost, Full.sourceHints, Full.ImportHints.merge]
termination_by batch.entries.val.length - i.val
decreasing_by scalar_decr_tac

theorem fold_spec (one : ItemSpec) (src : Slice U8) (batch : Batch) (t : file_module.Table)
    (d : Usize) {s : Parser} {rows : Full.FirstRows (specSource src) batch.kind.spec}
    (h32 : U32.max < Usize.max) (seen : file_module.Scanned (specSource src) s t)
    (log : batch.log.Valid)
    (entries : file.Entries (specSource src) {s with log := batch.log} batch.entries.val rows) :
    fold src batch t d ⦃ r => HintPost (specSource src) d.val (Full.sourceHints rows) r ⦄ := by
  rw [fold, empty_eq, Std.bind_ok]
  simpa [Hints.view, Full.ImportHints.merge] using
    (fold_steps one src batch t d ⟨false, false⟩ 0#usize (s := s) h32 seen log entries)

theorem source_hints_using (one : ItemSpec) (src : Slice U8) (pass : file.FirstPass) (d : Usize)
    {first : Full.FirstRows (specSource src) pass.kind.spec}
    (valid : pass.Valid (specSource src) first) (h32 : U32.max < Usize.max) :
    source_hints src pass d ⦃ r => HintPost (specSource src) d.val (Full.sourceHints first) r ⦄ := by
  unfold source_hints
  step with file_module.scan_spec file_module.inspect_spec file_module.inspect_total src pass.state
    as ⟨t, seen⟩
  exact fold_spec one src ⟨pass.kind, pass.state.log, alloc.vec.Vec.deref pass.entries⟩ t d
    h32 (s := pass.state) seen valid.log (by simpa [alloc.vec.Vec.deref] using valid.entries)

end seedbed_typescript.parser.full.file_hints
