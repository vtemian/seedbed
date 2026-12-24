import Proofs.TypeScript.Parser.FullHintTouchOps
import Spec.TypeScript.Full.HintLedger
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace

open Spec.TypeScript

structure Parts where
  closed : List Slot
  pending : List Slot

def Parts.push (p : Parts) (x : Slot) : Parts :=
  if x.boundary then ⟨p.closed ++ p.pending ++ [x], []⟩
  else ⟨p.closed, p.pending ++ [x]⟩

def parts (xs : List Slot) : Parts := xs.foldl Parts.push ⟨[], []⟩

theorem parts_push (xs : List Slot) (x : Slot) :
    parts (xs ++ [x]) = (parts xs).push x := by simp [parts]

theorem parts_join (xs : List Slot) :
    (parts xs).closed ++ (parts xs).pending = xs := by
  have go (ys : List Slot) (p : Parts) :
      (ys.foldl Parts.push p).closed ++ (ys.foldl Parts.push p).pending =
        p.closed ++ p.pending ++ ys := by
    induction ys generalizing p with
    | nil => simp
    | cons x ys ih =>
      rw [List.foldl_cons, ih]
      cases h : x.boundary <;> simp [Parts.push, h]
  exact go xs ⟨[], []⟩

structure View where
  closed : List Slot
  current : Full.HintReport

namespace View

instance : HAppend View Full.HintReport View where
  hAppend a b := ⟨a.closed, a.current ++ b⟩

@[simp] theorem assoc (a : View) (b c : Full.HintReport) :
    (a ++ b) ++ c = a ++ (b ++ c) := by
  change View.mk a.closed ((a.current ++ b) ++ c) = View.mk a.closed (a.current ++ (b ++ c))
  rw [Full.HintReport.assoc]

@[simp] theorem append_empty (a : View) : a ++ Full.HintReport.empty = a := by
  change View.mk a.closed (a.current ++ Full.HintReport.empty) = a
  rw [Full.HintReport.append_empty]

def tokens (a : View) : List Token :=
  a.closed.map (fun x => specToken x.token) ++ a.current.tokens

theorem tokens_append (a : View) (b : Full.HintReport) :
    (a ++ b).tokens = a.tokens ++ b.tokens := by
  unfold tokens
  rw [List.append_assoc]
  rfl

end View

def view (xs : List Slot) : View := ⟨(parts xs).closed, report (parts xs).pending⟩

theorem view_push (xs : List Slot) (x : Slot) (h : x.boundary = false) :
    view (xs ++ [x]) = view xs ++ report [x] := by
  simp only [view, parts_push, Parts.push, h, Bool.false_eq_true, ↓reduceIte, report_append]
  rfl

theorem view_seal (xs : List Slot) (x : Slot) (h : x.boundary = true) :
    view (xs ++ [x]) = ⟨xs ++ [x], Full.HintReport.empty⟩ := by
  simp only [view, parts_push, Parts.push, h, ↓reduceIte, parts_join]
  rfl

namespace Trace

def observed (t : Trace) : View := view t.entries

def Clean (t : Trace) : Prop := t.observed = ⟨t.entries, Full.HintReport.empty⟩

theorem clean_empty {s : Trace} (h : s.entries = []) : s.Clean := by
  rw [Clean, observed, h]
  rfl

theorem observed_push {s t : Trace} {x : token.Token}
    (add : t.entries = s.entries ++ [⟨x, false, false, false⟩]) :
    t.observed = s.observed ++ Full.HintReport.bare [specToken x] := by
  rw [observed, add, view_push _ _ rfl]
  congr 1
  simp [report, Full.HintReport.bare]

theorem observed_eq {s t : Trace} (eq : t.entries = s.entries) : t.observed = s.observed :=
  congrArg view eq

theorem tokens_observed (s : Trace) : s.tokens.map specToken = s.observed.tokens := by
  have eq := congrArg (List.map fun x : Slot => specToken x.token) (parts_join s.entries)
  simp only [List.map_append] at eq
  simpa [tokens, observed, view, View.tokens, report, Function.comp_def] using eq.symm

theorem tokens_of_seen {s t : Trace} {tr : Initial.Derivation}
    (seen : t.observed = s.observed ++ tr.observed) :
    t.tokens.map specToken = s.tokens.map specToken ++ tr.tokens := by
  rw [tokens_observed, seen, View.tokens_append, tokens_observed]
  rfl

theorem suffix_seen {s t : Trace} {tr : Initial.Derivation}
    (clean : s.Clean) (seen : t.observed = s.observed ++ tr.observed) :
    parser.full.Recorded s.entries t.entries tr := by
  rw [clean] at seen
  have saved : (parts t.entries).closed = s.entries := congrArg View.closed seen
  have obs : report (parts t.entries).pending = Full.HintReport.empty ++ tr.observed :=
    congrArg View.current seen
  refine ⟨(parts t.entries).pending, ?_, ?_⟩
  · rw [← saved, parts_join]
  · rwa [Full.HintReport.empty_append] at obs

theorem fresh_seen {s t : Trace} {tr : Initial.Derivation}
    (empty : s.entries = []) (seen : t.observed = s.observed ++ tr.observed) :
    report t.entries = Full.HintReport.ofTrace tr := by
  have exactSuffix := (suffix_seen (clean_empty empty) seen).slice
  simpa [empty] using exactSuffix

end Trace

end seedbed_typescript.trace
