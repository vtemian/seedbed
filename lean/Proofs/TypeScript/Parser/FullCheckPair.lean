import Proofs.TypeScript.Parser.FullCheckEvaluate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

structure Pair.Rel (p : Pair) (r : Full.Best × Full.Best) : Prop where
  first : Winner p.first r.1
  second : Winner p.second r.2

def Pair.Exact (p : Pair) (ordered : List Full.SyntaxIssue) : Prop :=
  ∃ r : Full.Best × Full.Best, p.Rel r ∧ r.1.toList ++ r.2.toList = ordered

private theorem first_pair (x y : Full.Best) :
    Full.firstIssue (x.toList ++ y.toList) = Full.earlier x y := by
  cases x <;> cases y <;> rfl

theorem implements_pair {env : Full.CheckEnv} {v : Full.Visit} {entries : Full.RankedChecks}
    {hits : Result Pair}
    (exactHits : hits ⦃ p => p.Exact (entries.filterMap (Full.SyntaxCheck.issue env v)) ⦄) :
    Implements env v entries (fun best => do
      let p ← hits
      let staged ← earlier best p.first
      earlier staged p.second) := by
  intro b a previous
  apply WP.spec_bind exactHits
  rintro p ⟨⟨l, r⟩, rel, eq⟩
  rw [Full.runRanked_eq, ← eq, first_pair, ← Full.earlier_assoc]
  apply WP.spec_bind (earlier_spec previous rel.first)
  exact fun _ seen => earlier_spec seen rel.second

end seedbed_typescript.parser.full.checked
