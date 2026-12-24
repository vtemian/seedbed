import Proofs.TypeScript.Parser.FullHintObserved
import Spec.TypeScript.Full.FileElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace.Trace

open Spec.TypeScript

private theorem snoc {xs : List Slot} (ne : xs ≠ []) : ∃ ys x, xs = ys ++ [x] := by
  cases hr : xs.reverse with
  | nil => simp at hr; contradiction
  | cons x ys =>
    refine ⟨ys.reverse, x, ?_⟩
    simpa using congrArg List.reverse hr

theorem seal_seen {s t u : Trace} {src : Source} {kind : FileKind} {entry : Full.FileElement src kind}
    (clean : s.Clean)
    (seen : t.observed = s.observed ++ entry.trace.observed)
    (finish : Changed sealed t u) :
    u.Clean ∧ parser.full.Recorded s.entries u.entries entry.trace := by
  obtain ⟨xs, eq, obs⟩ := suffix_seen clean seen
  have fresh : xs ≠ [] := by
    intro bad
    have mapped := congrArg Full.HintReport.tokens obs
    rw [bad] at mapped
    exact (entry.segment.progress.mp entry.progress.1) mapped.symm
  obtain ⟨ys, last, rfl⟩ := snoc fresh
  rw [← List.append_assoc] at eq
  have wrote := finish.2.2 _ _ eq
  constructor
  · rw [Clean, observed, wrote, view_seal _ _ rfl]
  · refine ⟨ys ++ [sealed last], by rw [← List.append_assoc, wrote], ?_⟩
    rw [report_append] at obs
    rw [report_append]
    exact obs

theorem close_spec {s t : Trace} {src : Source} {kind : FileKind} {entry : Full.FileElement src kind}
    (valid : t.Valid) (clean : s.Clean)
    (seen : t.observed = s.observed ++ entry.trace.observed) :
    «seal» t ⦃ u => u.Valid ∧ u.live = t.live ∧ u.Clean ∧
      parser.full.Recorded s.entries u.entries entry.trace ⦄ := by
  apply WP.spec_mono (seal_spec t valid)
  intro u finish
  exact ⟨finish.1, finish.2.1, seal_seen (entry := entry) clean seen finish⟩

end seedbed_typescript.trace.Trace
