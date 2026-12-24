import Proofs.TypeScript.Parser.FullHintRecorded
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace

open Spec.TypeScript

inductive Event where
  | left
  | imported

def Event.owner : Event → Rule
  | .left => .left_hand_side
  | .imported => .import_type

def Event.set (e : Event) (slot : Slot) : Slot :=
  match e with
  | .left => { slot with left := true }
  | .imported => { slot with imported := true }

theorem Event.report_set (e : Event) (xs : List Slot) (x : Slot) :
    report (xs ++ [e.set x]) =
      Full.HintReport.mark e.owner x.token.span.stop.val (report (xs ++ [x])) := by
  rw [report_append, report_append, Full.HintReport.mark_append]
  congr 1
  cases e <;> simp [report, Event.set, Event.owner, Full.HintReport.mark]
  all_goals first
    | funext p; cases h : x.token.span.stop.val == p <;> simp [h]
    | cases h : x.imported <;> simp [h]

def Event.Touches (e : Event) (before after : Trace) : Prop :=
  after.Valid ∧ after.live = before.live ∧
  ∀ xs x, before.entries = xs ++ [x] → after.entries = xs ++ [e.set x]

end seedbed_typescript.trace

namespace seedbed_typescript.parser.full.Recorded

open Spec.TypeScript

private theorem slot_end {src : Source} {mode : Mode} {pos stop : Nat} {xs : List Token} {t : Token}
    (h : Initial.Segment src mode pos stop (xs ++ [t])) : t.span.stop = stop := by
  induction xs generalizing pos with
  | nil =>
    cases h with
    | cons _ _ tail => cases tail; rfl
  | cons _ _ ih => cases h with | cons _ _ tail => exact ih tail

private theorem final_slot {xs : List trace.Slot} (ne : xs ≠ []) :
    ∃ ys x, xs = ys ++ [x] := by
  cases hr : xs.reverse with
  | nil => simp at hr; contradiction
  | cons x ys =>
    refine ⟨ys.reverse, x, ?_⟩
    simpa using congrArg List.reverse hr

theorem touched {src : Source} {mode : Mode} {pos stop : Nat} {tr : Initial.Derivation}
    {a : List trace.Slot} {t u : trace.Trace} {e : trace.Event}
    (seen : Recorded a t.entries tr) (seg : Initial.Segment src mode pos stop tr.tokens)
    (lt : pos < stop) (changed : e.Touches t u) (label : String) (start : Nat) :
    Recorded a u.entries {tr with marks := ⟨e.owner, label, start, stop⟩ :: tr.marks} := by
  obtain ⟨xs, eq, obs⟩ := seen
  have tokens := congrArg Full.HintReport.tokens obs
  change xs.map (fun x => specToken x.token) = tr.tokens at tokens
  have ne : xs ≠ [] := by
    intro bad
    exact (seg.progress.mp lt) (by rw [← tokens, bad]; rfl)
  obtain ⟨ys, last, rfl⟩ := final_slot ne
  rw [← tokens, List.map_append, List.map_singleton] at seg
  have finish : last.token.span.stop.val = stop := slot_end seg
  rw [← List.append_assoc] at eq
  refine ⟨ys ++ [e.set last], ?_, ?_⟩
  · rw [← List.append_assoc]
    exact changed.2.2 _ _ eq
  · rw [trace.Event.report_set, finish, obs, Full.HintReport.ofTrace_tag]

end seedbed_typescript.parser.full.Recorded
