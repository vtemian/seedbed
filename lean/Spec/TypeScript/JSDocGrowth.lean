import Spec.TypeScript.RunHitLe
import Spec.TypeScript.JSDocEvalExpand
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {g : Grammar Out} {src : Source} {depth : Nat}
  {entry : Option Nat} {r : Rule} {ctx : Context} {pos stop : Nat}
  {v : Out r} {tr : Derivation}

theorem run_hit_le (h : run g src depth entry r ctx pos = .hit v stop tr) : pos ≤ stop :=
  Initial.runFrom_hit_le (run_hit h)

theorem run_progress {d : Ranks} (valid : ∀ s, d.checked g s = true)
    (strict : d.strict r = true) (le : pos ≤ src.length)
    (hit : runFrom g src depth entry r ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have present : (g r).isSome = true := by
    cases hb : g r with
    | some => rfl
    | none => cases depth <;> simp [runFrom, hb] at hit
  have enough := Ranks.runFrom_settled (ctx := ctx) valid entry present le (d.enough src pos r)
  have same : runFrom g src depth entry r ctx pos = runFrom g src (d.fuel src) entry r ctx pos := by
    rcases Nat.le_total depth (d.fuel src) with left | right
    · obtain ⟨more, rhs⟩ := Nat.exists_eq_add_of_le left
      rw [rhs]
      exact (runFrom_stable g src depth more entry r ctx pos).resolve_left (by simp [hit])
    · obtain ⟨more, rhs⟩ := Nat.exists_eq_add_of_le right
      rw [rhs]
      apply Eq.symm
      apply (runFrom_stable g src (d.fuel src) more entry r ctx pos).resolve_left
      intro impossible
      rw [impossible] at enough
      exact enough
  rw [← same, hit] at enough
  exact ⟨enough.2.2 strict, enough.2.1⟩

theorem incremental_progress {extra : Rule → Bool} {v : Full.Value r}
    (strict : Full.ranks.strict r = true) (le : pos ≤ src.length)
    (hit : run (Full.incremental extra) src depth entry r ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have raw := run_hit hit
  have stable := (Full.incremental_unrestrict extra).runFrom_stable src depth entry r ctx pos
  have same := stable.fixed (by intro s; rw [raw]; intro h; cases h)
  rw [same] at raw
  exact run_progress Full.grammar_checked strict le raw

end Spec.TypeScript.Initial.Doc
