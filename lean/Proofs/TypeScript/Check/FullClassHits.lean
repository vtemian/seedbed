import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullHeritageHits
import Proofs.TypeScript.Check.FullChoiceClassPrivate
import Proofs.TypeScript.Check.FullChoiceFieldCheck
import Spec.TypeScript.Full.CheckFlowRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack check_view

structure ClassHits (env : Full.CheckEnv) (v : Full.Visit) (h p : Option Issue)
    (f : check.field_check.Hits) (d : Option Issue) : Prop where
  heritage : AllHits h (Full.ChoiceHeritageCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  «private» : AllHits p (Full.ChoiceClassPrivate.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  field : AllHits f.problem (Full.ChoiceFieldCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))
  initializer : f.initializer.map specSpan = Full.Fields.unassigned.run env v
  decorator : AllHits d (Full.ChoiceDecoratorCheck.group.entries.filterMap
    (Full.SyntaxCheck.issue env v))

theorem ClassHits.apply {env : Full.CheckEnv} {v : Full.Visit} {h p : Option Issue}
    {f : check.field_check.Hits} {d : Option Issue} (hits : ClassHits env v h p f d) :
    Implements env v Full.FlowCheck.classes.entries (fun best => do
      let best ← earlier best h
      let best ← earlier best p
      let best ← earlier best f.problem
      let best ← record best FIELD_ABSTRACT f.initializer
      earlier best d) := by
  have heritage : Implements env v Full.ChoiceHeritageCheck.group.entries
      (fun best => earlier best h) := AllHits.apply hits.heritage
  have hidden : Implements env v Full.ChoiceClassPrivate.group.entries
      (fun best => earlier best p) := AllHits.apply hits.private
  have field : Implements env v Full.ChoiceFieldCheck.group.entries
      (fun best => earlier best f.problem) := AllHits.apply hits.field
  have initial := @record_slot env v FIELD_ABSTRACT Full.Fields.unassigned _
    (by unfold FIELD_ABSTRACT; exact Full.Fields.unassigned_index) hits.initializer
  have decorator : Implements env v Full.ChoiceDecoratorCheck.group.entries
      (fun best => earlier best d) := AllHits.apply hits.decorator
  intro x y previous
  have combined := (heritage.append (hidden.append (field.append (initial.append decorator))))
    previous
  rw [show FIELD_ABSTRACT.val = 131 by unfold FIELD_ABSTRACT; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
