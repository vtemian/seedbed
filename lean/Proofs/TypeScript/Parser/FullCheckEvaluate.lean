import Proofs.TypeScript.Parser.FullCheckView
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript

abbrev Evaluator := Option Issue → Result (Option Issue)

def Implements (env : Full.CheckEnv) (v : Full.Visit) (checks : Full.RankedChecks)
    (f : Evaluator) : Prop :=
  ∀ {b a}, Winner b a → f b ⦃ r => Winner r (Full.runRanked checks env v a) ⦄

namespace Implements

variable {env : Full.CheckEnv} {v : Full.Visit} {xs ys : Full.RankedChecks} {f g : Evaluator}

theorem append (left : Implements env v xs f) (right : Implements env v ys g) :
    Implements env v (xs ++ ys) (fun best => do
      let x ← f best
      g x) := by
  intro b a previous
  rw [Full.runRanked_append]
  apply WP.spec_bind (left previous)
  exact fun _ seen => right seen

theorem skip (quiet : ∀ p ∈ xs, p.1.run env v = none) :
    Implements env v xs (fun best => ok best) := by
  intro b a previous
  rw [Full.runRanked_skip xs env v quiet, WP.spec_ok]
  exact previous

theorem single {p : Usize} {c : Full.SyntaxCheck} {read : Result (Option text.Span)}
    (index : Full.syntaxChecks[p.val]? = some c)
    (hit : read ⦃ s => s.map specSpan = c.run env v ⦄) :
    Implements env v [(c, p.val)] (fun best => do
      let s ← read
      earlier best (s.map fun span => ⟨p, span⟩)) := by
  intro b a previous
  apply WP.spec_bind hit
  exact fun _ result => record_spec index result previous

end Implements

theorem Sound.independent {ops : Operations} {p : Projection}
    {env : Full.CheckEnv} {checks : Full.RankedChecks}
    (next : ∀ {h n c xs}, p.node h n → p.suffix h c xs →
      ops.read h c ⦃ r => p.EdgeRel h r xs ⦄)
    (independent : Full.IgnoresRegex checks)
    (localProof : ∀ {h n s fs b a}, p.node h n → p.Path s fs → Winner b.best a →
      ops.evaluate h s b ⦃ r =>
        Winner r.best (Full.runRanked checks env ⟨n, Full.CheckCursor.path fs⟩ a) ⦄) :
    Sound ops p (Full.visitBest checks env) (fun _ => True) := by
  refine ⟨next, ?_⟩
  intro h n s fs b a node path previous _
  rw [Full.visitBest_once independent]
  exact WP.spec_mono (localProof node path previous) fun _ got => ⟨got, trivial⟩

end seedbed_typescript.parser.full.check_stack
