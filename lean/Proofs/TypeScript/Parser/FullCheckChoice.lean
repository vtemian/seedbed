import Spec.TypeScript.Full.CheckChoice
import Proofs.TypeScript.Parser.FullCheckEvaluate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript

inductive Reports {r : Rule} (g : Full.ChoiceGroup r) :
    Option Issue → Full.ChoiceAnswer r → Prop
  | none : Reports g none none
  | hit {x : Issue} {k : Alternative r} {s : Span}
      (member : (k, x.priority.val) ∈ g.rows) (span : specSpan x.span = s) :
      Reports g (some x) (some (k, s))

def AllHits (res : Option Issue) (xs : List Full.SyntaxIssue) : Prop :=
  ∃ best, Winner res best ∧ best.toList = xs

namespace Reports

variable {r : Rule} {g : Full.ChoiceGroup r} {env : Full.CheckEnv} {v : Full.Visit}

theorem exact_hits {res : Option Issue} (ok : g.Registered)
    (report : Reports g res (g.classifier env v)) :
    AllHits res (g.entries.filterMap (Full.SyntaxCheck.issue env v)) := by
  generalize eq : g.classifier env v = verdict at report
  cases report with
  | none => exact ⟨Option.none, .none, (g.no_candidates eq).symm⟩
  | @hit x k s mem span =>
    refine ⟨some ⟨r, k, s, x.priority.val⟩, .some ⟨rfl, span, ?_⟩, ?_⟩
    · exact g.registered_key ok mem
    · exact (g.one_candidate eq mem).symm

theorem implements {read : Result (Option Issue)} (ok : g.Registered)
    (steps : read ⦃ res => Reports g res (g.classifier env v) ⦄) :
    Implements env v g.entries (fun best => do
      let hit ← read
      earlier best hit) := by
  intro b a previous
  apply WP.spec_bind steps
  intro hit found
  obtain ⟨winner, rel, emissions⟩ := exact_hits ok found
  rw [Full.runRanked_eq, ← emissions]
  cases winner <;> exact earlier_spec previous rel

end Reports

theorem AllHits.apply {env : Full.CheckEnv} {visit : Full.Visit} {entries : Full.RankedChecks}
    {out : Option Issue}
    (exactHits : AllHits out (entries.filterMap (Full.SyntaxCheck.issue env visit))) :
    Implements env visit entries (fun best => earlier best out) := by
  intro b a previous
  obtain ⟨selected, winner, eq⟩ := exactHits
  rw [Full.runRanked_eq, ← eq]
  cases selected <;> exact earlier_spec previous winner

end seedbed_typescript.parser.full.check_stack
