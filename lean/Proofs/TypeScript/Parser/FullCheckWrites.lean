import Proofs.TypeScript.Parser.FullCheckLoop
import Proofs.TypeScript.Check.FullWrite
import Spec.TypeScript.Full.CheckWriteRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem writes_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (a : hits.assignment_target.Rel (Full.WriteCheck.invalid.run env v)
      (Full.WriteCheck.optional.run env v))
    (u : hits.update_target.Rel (Full.WriteCheck.badUpdate.run env v)
      (Full.WriteCheck.optionalUpdate.run env v)) :
    Implements env v Full.WriteCheck.entries (writes hits) := by
  have p := @record_slot env v ASSIGNMENT_INVALID Full.WriteCheck.invalid _
    (by unfold ASSIGNMENT_INVALID; exact Full.WriteCheck.invalid_index) a.first
  have q := @record_slot env v ASSIGNMENT_OPTIONAL Full.WriteCheck.optional _
    (by unfold ASSIGNMENT_OPTIONAL; exact Full.WriteCheck.optional_index) a.second
  have r := @record_slot env v UPDATE_INVALID Full.WriteCheck.badUpdate _
    (by unfold UPDATE_INVALID; exact Full.WriteCheck.badUpdate_index) u.first
  have t := @record_slot env v UPDATE_OPTIONAL Full.WriteCheck.optionalUpdate _
    (by unfold UPDATE_OPTIONAL; exact Full.WriteCheck.optionalUpdate_index) u.second
  intro best answer prior
  rw [writes]
  have combined := (p.append (q.append (r.append t))) prior
  rw [show ASSIGNMENT_INVALID.val = 26 by unfold ASSIGNMENT_INVALID; rfl,
    show ASSIGNMENT_OPTIONAL.val = 27 by unfold ASSIGNMENT_OPTIONAL; rfl,
    show UPDATE_INVALID.val = 28 by unfold UPDATE_INVALID; rfl,
    show UPDATE_OPTIONAL.val = 29 by unfold UPDATE_OPTIONAL; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
