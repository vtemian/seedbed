import Proofs.TypeScript.View
import Spec.TypeScript.Full.CheckRankedVisit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript

abbrev Keys := List (Rule × String)

structure Issue.RelFor (keys : Keys) (x : Issue) (i : Full.SyntaxIssue) : Prop where
  priority : x.priority.val = i.priority
  span : specSpan x.span = i.span
  key : keys[x.priority.val]? = some (i.rule, i.alternative.val)

inductive WinnerFor (keys : Keys) : Option Issue → Full.Best → Prop
  | none : WinnerFor keys none none
  | some {x : Issue} {i : Full.SyntaxIssue} (hit : x.RelFor keys i) : WinnerFor keys (some x) (some i)

abbrev Issue.Rel := Issue.RelFor Full.checkAlternatives

abbrev Winner := WinnerFor Full.checkAlternatives

theorem Winner.none : Winner Option.none Option.none := WinnerFor.none

theorem Winner.some {x : Issue} {i : Full.SyntaxIssue} (hit : x.Rel i) :
    Winner (Option.some x) (Option.some i) := WinnerFor.some hit

theorem Winner.hit {env : Full.CheckEnv} {v : Full.Visit} {p : Usize} {c : Full.SyntaxCheck}
    {s : text.Span} (index : Full.syntaxChecks[p.val]? = Option.some c)
    (reported : c.run env v = Option.some (specSpan s)) :
    Winner (Option.some ⟨p, s⟩) (Full.SyntaxCheck.issue env v (c, p.val)) := by
  simp only [Full.SyntaxCheck.issue, reported, Option.map_some]
  apply Winner.some
  refine ⟨rfl, rfl, ?_⟩
  simp only [Full.checkAlternatives, List.getElem?_map, index, Option.map_some]

theorem earlier_for_spec {keys : Keys} {l r : Option Issue} {a b : Full.Best}
    (hl : WinnerFor keys l a) (hr : WinnerFor keys r b) :
    earlier l r ⦃ best => WinnerFor keys best (Full.earlier a b) ⦄ := by
  cases hl with
  | none => simpa [earlier, Full.earlier, WP.spec_ok] using hr
  | @some x i hx =>
    cases hr with
    | none => simpa [earlier, Full.earlier, WP.spec_ok] using WinnerFor.some hx
    | @some y j hy =>
      have key : i.noLater j ↔ x.span.start.val < y.span.start.val ∨
          x.span.start.val = y.span.start.val ∧ x.priority.val ≤ y.priority.val := by
        rw [Full.SyntaxIssue.noLater, ← hx.priority, ← hy.priority, ← hx.span, ← hy.span]
        rfl
      simp only [earlier, Full.earlier]
      split
      · split
        · rw [ite_eq_left (key.mpr (Or.inr ⟨by scalar_tac, by scalar_tac⟩)), WP.spec_ok]
          exact WinnerFor.some hx
        · rw [ite_eq_right (mt key.mp (by rintro (h | ⟨_, h⟩) <;> scalar_tac)), WP.spec_ok]
          exact WinnerFor.some hy
      · split
        · rw [ite_eq_left (key.mpr (Or.inl (by scalar_tac))), WP.spec_ok]
          exact WinnerFor.some hx
        · rw [ite_eq_right (mt key.mp (by rintro (h | ⟨h, _⟩) <;> scalar_tac)), WP.spec_ok]
          exact WinnerFor.some hy

theorem earlier_spec {l r : Option Issue} {a b : Full.Best}
    (hl : Winner l a) (hr : Winner r b) :
    earlier l r ⦃ best => Winner best (Full.earlier a b) ⦄ :=
  earlier_for_spec hl hr

theorem record_spec {env : Full.CheckEnv} {v : Full.Visit} {p : Usize} {c : Full.SyntaxCheck}
    {s : Option text.Span} {best : Option Issue} {b : Full.Best}
    (index : Full.syntaxChecks[p.val]? = some c) (found : s.map specSpan = c.run env v)
    (old : Winner best b) :
    earlier best (s.map fun span => ⟨p, span⟩) ⦃ r =>
      Winner r (Full.runRanked [(c, p.val)] env v b) ⦄ := by
  change earlier best (s.map fun span => ⟨p, span⟩) ⦃ r =>
    Winner r (Full.earlier b (Full.SyntaxCheck.issue env v (c, p.val))) ⦄
  apply earlier_spec old
  cases s with
  | none =>
    rw [Full.SyntaxCheck.issue]
    simp only [← found, Option.map_none]
    exact .none
  | some x => exact .hit index found.symm

end seedbed_typescript.parser.full.check_stack
