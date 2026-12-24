import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullChoiceObjectCheck
import Proofs.TypeScript.Check.FullObjectSpans
import Spec.TypeScript.Full.CheckFlowRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem objects_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : check.object_check.Hits}
    (rel : hits.Rel env v) :
    Implements env v Full.Objects.segment.entries (objects hits) := by
  have s0 := @record_slot env v OBJECT_COVER Full.Objects.cover _
    (by unfold OBJECT_COVER; exact Full.Objects.cover_index) rel.cover
  have s1 := @record_slot env v OBJECT_OPTIONAL Full.Objects.optional _
    (by unfold OBJECT_OPTIONAL; exact Full.Objects.optional_index) rel.optional
  have s2 := @record_slot env v OBJECT_DEFINITE Full.Objects.definite _
    (by unfold OBJECT_DEFINITE; exact Full.Objects.definite_index) rel.definite
  have s3 := @record_slot env v OBJECT_PRIVATE Full.Objects.privateName _
    (by unfold OBJECT_PRIVATE; exact Full.Objects.private_index) rel.secret
  have s4 := @record_slot env v OBJECT_BIGINT Full.Objects.bigintName _
    (by unfold OBJECT_BIGINT; exact Full.Objects.bigint_index) rel.bigint
  have s5 := @record_slot env v OBJECT_COMMA Full.Objects.computed _
    (by unfold OBJECT_COMMA; exact Full.Objects.computed_index) rel.computed
  have problem : Implements env v Full.ChoiceObjectCheck.group.entries
      (fun best => earlier best hits.problem) :=
    AllHits.apply (Reports.exact_hits Full.ChoiceObjectCheck.registered rel.problem)
  intro best answer prior
  rw [objects, Full.Objects.entries_eq]
  have combined := (s0.append (problem.append (s1.append (s2.append (s3.append
    (s4.append s5)))))) prior
  rw [show OBJECT_COVER.val = 56 by unfold OBJECT_COVER; rfl,
    show OBJECT_OPTIONAL.val = 61 by unfold OBJECT_OPTIONAL; rfl,
    show OBJECT_DEFINITE.val = 62 by unfold OBJECT_DEFINITE; rfl,
    show OBJECT_PRIVATE.val = 63 by unfold OBJECT_PRIVATE; rfl,
    show OBJECT_BIGINT.val = 64 by unfold OBJECT_BIGINT; rfl,
    show OBJECT_COMMA.val = 65 by unfold OBJECT_COMMA; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
