import Proofs.TypeScript.Parser.FullHintObserved
import Spec.TypeScript.JSDocHintSegment
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace.Trace

open Spec.TypeScript

private theorem final_slot {xs : List Slot} (ne : xs ≠ []) : ∃ ys x, xs = ys ++ [x] := by
  cases hr : xs.reverse with
  | nil => simp at hr; contradiction
  | cons x ys =>
    refine ⟨ys.reverse, x, ?_⟩
    simpa using congrArg List.reverse hr

private theorem view_change (xs : List Slot) (last : Slot) (ev : Event)
    (openSlot : last.boundary = false) :
    view (xs ++ [ev.set last]) =
      { view (xs ++ [last]) with current := Full.HintReport.mark ev.owner
          last.token.span.stop.val (view (xs ++ [last])).current } := by
  have openMark : (ev.set last).boundary = false := by cases ev <;> exact openSlot
  rw [view_push _ _ openMark, view_push _ _ openSlot]
  have change := Event.report_set ev [] last
  simp only [List.nil_append] at change
  rw [change]
  exact congrArg (View.mk (view xs).closed)
    (Full.HintReport.mark_right (view xs).current (report [last]) ev.owner last.token.span.stop.val).symm

theorem observed_touch {src : Source} {mode : Mode} {pos stop : Nat} {tr : Initial.Derivation}
    {s t u : Trace} {ev : Event}
    (hp : s.entries <+: t.entries) (seen : t.observed = s.observed ++ tr.observed)
    (seg : Initial.Doc.Logical src mode pos stop tr.tokens) (positive : pos < stop)
    (changed : ev.Touches t u) (label : String) (start : Nat) :
    s.entries <+: u.entries ∧
      u.observed = s.observed ++
        Initial.Derivation.observed {tr with marks := ⟨ev.owner, label, start, stop⟩ :: tr.marks} := by
  obtain ⟨suffix, eq⟩ := hp
  have raw := tokens_of_seen seen
  simp only [Trace.tokens, ← eq, List.map_append] at raw
  have tokens : suffix.map (fun x => specToken x.token) = tr.tokens := by
    simpa [Function.comp_def] using List.append_cancel_left raw
  have advances := seg.nonempty positive
  have ne : suffix ≠ [] := by
    intro bad
    exact (seg.nonempty positive) (by rw [← tokens, bad]; rfl)
  obtain ⟨xs, last, rfl⟩ := final_slot ne
  rw [← tokens, List.map_append, List.map_singleton] at seg
  have finish : last.token.span.stop.val = stop := seg.final_stop
  rw [← List.append_assoc] at eq
  have wrote := changed.2.2 _ _ eq.symm
  have openSlot : last.boundary = false := by
    cases b : last.boundary with
    | false => rfl
    | true =>
      have endTrace := congrArg (fun v => v.current.tokens) seen
      rw [observed, ← eq, view_seal _ _ b] at endTrace
      change [] = s.observed.current.tokens ++ tr.tokens at endTrace
      have empty := (List.append_eq_nil_iff.mp endTrace.symm).2
      exact False.elim (advances empty)
  constructor
  · exact ⟨xs ++ [ev.set last], by rw [← List.append_assoc, wrote]⟩
  · rw [observed, wrote, view_change _ _ _ openSlot, eq, finish, ← observed, seen,
      Initial.Derivation.observed_tag]
    exact congrArg (View.mk s.observed.closed)
      (Full.HintReport.mark_right s.observed.current tr.observed ev.owner stop)

end seedbed_typescript.trace.Trace
