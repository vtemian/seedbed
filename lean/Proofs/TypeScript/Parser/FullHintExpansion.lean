import Proofs.TypeScript.Parser.FullHintObserved
import Spec.TypeScript.JSDocHintSegment
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.trace

open Spec.TypeScript

def physical (src : Source) (mode : Mode) (xs : List Slot) : Full.HintReport :=
  { report xs with tokens := (report xs).tokens.flatMap (Initial.Doc.expandToken src mode) }

theorem physical_append (src : Source) (mode : Mode) (xs ys : List Slot) :
    physical src mode (xs ++ ys) = physical src mode xs ++ physical src mode ys := by
  simp only [physical, report_append, Full.HintReport.append, List.flatMap_append]; rfl

theorem physical_cons (src : Source) (mode : Mode) (x : Slot) (xs : List Slot) :
    physical src mode (x :: xs) = physical src mode [x] ++ physical src mode xs :=
  physical_append src mode [x] xs

theorem physical_empty (src : Source) (mode : Mode) :
    physical src mode [] = Full.HintReport.empty := rfl

theorem physical_raw {src : Source} {mode : Mode} {x : Slot}
    (eq : Initial.Doc.expandToken src mode (specToken x.token) = [specToken x.token]) :
    physical src mode [x] = report [x] := by
  simp [physical, report, eq]

def carry (x : Slot) (raw : token.Token) : Slot := { x with token := raw }

theorem physical_packet {src : Source} {mode : Mode} {x : Slot} {raw : token.Token}
    {before : List Token} (stable : Initial.Doc.Stable src mode (specToken x.token))
    (eq : Initial.Doc.expandToken src mode (specToken x.token) = before ++ [specToken raw]) :
    physical src mode [x] = Full.HintReport.bare before ++ report [carry x raw] := by
  obtain ⟨prior, final, ends, same⟩ := stable
  have final_eq : final = specToken raw := by
    have last := congrArg List.getLast? (ends.symm.trans eq)
    simpa using last
  subst final
  change raw.span.stop.val = x.token.span.stop.val at same
  change physical src mode [x] = Full.HintReport.append (Full.HintReport.bare before)
    (report [carry x raw])
  simp [physical, report, carry, Full.HintReport.bare, Full.HintReport.append, eq, same]

private theorem open_pending (xs : List Slot) : ∀ x ∈ (parts xs).pending, x.boundary = false := by
  have go (ys : List Slot) (p : Parts) (h : ∀ x ∈ p.pending, x.boundary = false) :
      ∀ x ∈ (ys.foldl Parts.push p).pending, x.boundary = false := by
    induction ys generalizing p with
    | nil => exact h
    | cons x ys ih =>
      rw [List.foldl_cons]
      apply ih
      cases hb : x.boundary
      · simp only [Parts.push, hb, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton]
        intro y member
        rcases member with mem | rfl
        · exact h _ mem
        exact hb
      · simp [Parts.push, hb]
  exact go xs ⟨[], []⟩ (by simp)

theorem view_append (base xs : List Slot) (openSlots : ∀ x ∈ xs, x.boundary = false) :
    view (base ++ xs) = view base ++ report xs := by
  induction xs generalizing base with
  | nil => rw [List.append_nil]; exact (View.append_empty (view base)).symm
  | cons x xs ih =>
    rw [show base ++ x :: xs = (base ++ [x]) ++ xs by simp]
    rw [ih _ (fun y hy => openSlots _ (List.mem_cons_of_mem _ hy)),
      view_push _ _ (openSlots x (by simp)), View.assoc]
    exact congrArg (fun r : Full.HintReport => view base ++ r) (report_append [x] xs).symm

def Replays (src : Source) (mode : Mode) (xs : List Slot) : Prop :=
  ∀ x ∈ xs, x.boundary = false ∧ Initial.Doc.Stable src mode (specToken x.token)

namespace Trace

theorem observed_expansion {s t : Trace} {tr : Initial.Derivation} {suffix : List Slot}
    {src : Source} {mode : Mode}
    (more : s.entries ++ suffix = t.entries)
    (seen : t.observed = s.observed ++ tr.observed)
    (stable : ∀ x ∈ tr.tokens, Initial.Doc.Stable src mode x) :
    Replays src mode suffix ∧
    s.observed ++ physical src mode suffix =
      s.observed ++ (Initial.Doc.expandTrace src mode tr).observed := by
  have closed : (parts t.entries).closed = (parts s.entries).closed :=
    congrArg View.closed seen
  have eq : (parts t.entries).pending = (parts s.entries).pending ++ suffix := by
    have joined : (parts t.entries).closed ++ (parts t.entries).pending =
        (parts t.entries).closed ++ ((parts s.entries).pending ++ suffix) := by
      rw [parts_join, closed, ← List.append_assoc, parts_join, more]
    exact List.append_cancel_left joined
  have clear : ∀ x ∈ suffix, x.boundary = false := by
    intro x hx
    apply open_pending t.entries
    rw [eq]
    exact List.mem_append_right _ hx
  have step : s.observed ++ report suffix = s.observed ++ tr.observed := by
    rw [← seen, observed, observed, ← more, view_append _ _ clear]
  have tokens : (report suffix).tokens = tr.tokens := by
    have tokenEq := congrArg (fun v => v.current.tokens) step
    change s.observed.current.tokens ++ (report suffix).tokens =
      s.observed.current.tokens ++ tr.tokens at tokenEq
    exact List.append_cancel_left tokenEq
  constructor
  · intro x hx
    refine ⟨clear x hx, stable _ ?_⟩
    rw [← tokens]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · let update := fun v : View => { v with current := { v.current with
      tokens := s.observed.current.tokens ++ tr.tokens.flatMap (Initial.Doc.expandToken src mode) } }
    have changed := congrArg update step
    unfold physical
    rw [tokens]
    exact changed

end Trace

end seedbed_typescript.trace
