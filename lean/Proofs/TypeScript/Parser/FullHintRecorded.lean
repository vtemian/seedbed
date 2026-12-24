import Proofs.TypeScript.Parser.Trace
import Spec.TypeScript.Full.HintProbe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace

open Spec.TypeScript

def report (xs : List Slot) : Full.HintReport :=
  ⟨xs.map (fun x => specToken x.token),
    fun p => xs.any fun x => x.left && x.token.span.stop.val == p,
    xs.any Slot.imported⟩

theorem report_append (xs ys : List Slot) :
    report (xs ++ ys) = (report xs).append (report ys) := by
  simp [report, Full.HintReport.append]

def stops (xs : List Slot) : List Nat :=
  (xs.filter Slot.left).map fun x => x.token.span.stop.val

theorem stops_iff (xs : List Slot) (p : Nat) :
    p ∈ stops xs ↔ (report xs).left p = true := by
  simp [stops, report, and_assoc]

theorem probe_stops (src : Source) (ctx : Initial.Context) (xs : List Slot)
    {tr : Initial.Derivation} (seen : report xs = Full.HintReport.ofTrace tr) :
    Full.typeProbeImport src ctx tr =
      (stops xs).any (Full.hintAt src ctx (report xs).tokens) := by
  rw [seen]
  exact Full.typeProbeImport_stops src ctx tr (stops xs) (by intro p; rw [← seen, stops_iff])

end seedbed_typescript.trace

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def Recorded (before after : List trace.Slot) (tr : Initial.Derivation) : Prop :=
  ∃ delta, after = before ++ delta ∧ trace.report delta = Full.HintReport.ofTrace tr

namespace Recorded

variable {a b c : List trace.Slot} {x y : Initial.Derivation}

@[simp] theorem empty (a : List trace.Slot) : Recorded a a {} :=
  ⟨[], by simp, rfl⟩

theorem append (first : Recorded a b x) (second : Recorded b c y) :
    Recorded a c (x.append y) := by
  obtain ⟨xs, eq, seen⟩ := first
  obtain ⟨ys, more, read⟩ := second
  refine ⟨xs ++ ys, by rw [more, eq, List.append_assoc], ?_⟩
  rw [trace.report_append, seen, read, Full.HintReport.ofTrace_append]

theorem token {t : token.Token} (pushed : b = a ++ [⟨t, false, false, false⟩]) :
    Recorded a b {tokens := [specToken t]} := by
  refine ⟨_, pushed, ?_⟩
  simp [trace.report, Full.HintReport.ofTrace]

theorem tagged (h : Recorded a b x) (owner : Rule) (label : String) (start stop : Nat)
    (hl : owner ≠ .left_hand_side) (hi : owner ≠ .import_type) :
    Recorded a b {x with marks := ⟨owner, label, start, stop⟩ :: x.marks} := by
  obtain ⟨xs, eq, seen⟩ := h
  exact ⟨xs, eq, by rw [Full.HintReport.ordinary _ _ _ _ _ hl hi, seen]⟩

theorem relabel (h : Recorded a b x)
    (eq : Full.HintReport.ofTrace x = Full.HintReport.ofTrace y) : Recorded a b y := by
  obtain ⟨xs, more, seen⟩ := h
  exact ⟨xs, more, seen.trans eq⟩

theorem isPrefix (h : Recorded a b x) : a <+: b := by
  obtain ⟨xs, eq, _⟩ := h
  exact ⟨xs, eq.symm⟩

theorem slice (h : Recorded a b x) :
    trace.report (b.drop a.length) = Full.HintReport.ofTrace x := by
  obtain ⟨xs, eq, seen⟩ := h
  rw [eq, List.drop_left, seen]

theorem tokens {s t : trace.Trace} (h : Recorded s.entries t.entries x) :
    t.tokens.map specToken = s.tokens.map specToken ++ x.tokens := by
  obtain ⟨xs, eq, seen⟩ := h
  have mapped := congrArg Full.HintReport.tokens seen
  simp only [trace.Trace.tokens, eq, List.map_append, List.map_map]
  rw [show xs.map (specToken ∘ trace.Slot.token) = x.tokens from mapped]

end Recorded

end seedbed_typescript.parser.full
