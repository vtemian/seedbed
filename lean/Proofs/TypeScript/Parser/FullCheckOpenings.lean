import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullDirectives
import Proofs.TypeScript.Check.FullStrictNames
import Spec.TypeScript.Full.CheckFlowRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem openings_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : Candidates}
    (first : hits.directives.view = Full.DirectiveCheck.result env v)
    (second : hits.names.view = Full.StrictCheck.result env v) :
    Implements env v Full.FlowCheck.openings.entries (openings hits) := by
  have s0 := @record_slot env v DIRECTIVE_PARAMETER Full.DirectiveCheck.misplaced _
    (by unfold DIRECTIVE_PARAMETER; exact Full.DirectiveCheck.misplaced_index)
    (congrArg Full.DirectiveCheck.Result.parameter first)
  have s1 := @record_slot env v DIRECTIVE_STATEMENT Full.DirectiveCheck.statement _
    (by unfold DIRECTIVE_STATEMENT; exact Full.DirectiveCheck.statement_index)
    (congrArg Full.DirectiveCheck.Result.statement first)
  have s2 := @record_slot env v STRICT_RESERVED Full.StrictCheck.reserved _
    (by unfold STRICT_RESERVED; exact Full.StrictCheck.reserved_index)
    (congrArg Full.StrictCheck.Result.reserved second)
  have s3 := @record_slot env v STRICT_CONTEXTUAL Full.StrictCheck.contextual _
    (by unfold STRICT_CONTEXTUAL; exact Full.StrictCheck.contextual_index)
    (congrArg Full.StrictCheck.Result.contextual second)
  have s4 := @record_slot env v STRICT_RESTRICTED Full.StrictCheck.restricted _
    (by unfold STRICT_RESTRICTED; exact Full.StrictCheck.restricted_index)
    (congrArg Full.StrictCheck.Result.restricted second)
  have s5 := @record_slot env v STRICT_WITH Full.StrictCheck.withStatement _
    (by unfold STRICT_WITH; exact Full.StrictCheck.with_index)
    (congrArg Full.StrictCheck.Result.withStatement second)
  have s6 := @record_slot env v STRICT_DELETE Full.StrictCheck.deleted _
    (by unfold STRICT_DELETE; exact Full.StrictCheck.deleted_index)
    (congrArg Full.StrictCheck.Result.deleted second)
  have s7 := @record_slot env v STRICT_LABEL Full.StrictCheck.labelled _
    (by unfold STRICT_LABEL; exact Full.StrictCheck.labelled_index)
    (congrArg Full.StrictCheck.Result.labelled second)
  intro best answer prior
  rw [openings]
  have combined := (s0.append (s1.append (s2.append (s3.append (s4.append (s5.append
    (s6.append s7))))))) prior
  rw [show DIRECTIVE_PARAMETER.val = 0 by unfold DIRECTIVE_PARAMETER; rfl,
    show DIRECTIVE_STATEMENT.val = 1 by unfold DIRECTIVE_STATEMENT; rfl,
    show STRICT_RESERVED.val = 2 by unfold STRICT_RESERVED; rfl,
    show STRICT_CONTEXTUAL.val = 3 by unfold STRICT_CONTEXTUAL; rfl,
    show STRICT_RESTRICTED.val = 4 by unfold STRICT_RESTRICTED; rfl,
    show STRICT_WITH.val = 5 by unfold STRICT_WITH; rfl,
    show STRICT_DELETE.val = 6 by unfold STRICT_DELETE; rfl,
    show STRICT_LABEL.val = 7 by unfold STRICT_LABEL; rfl] at combined
  exact combined

end seedbed_typescript.parser.full.checked
