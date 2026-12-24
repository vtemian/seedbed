import Proofs.TypeScript.Parser.FullCheckGroup
import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullOperator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript

open check_stack source_file

theorem coalescing_priority : OPERATOR_COALESCING.val = 32 := by
  unfold OPERATOR_COALESCING
  rfl

theorem optional_tag_priority : OPERATOR_OPTIONAL_TAG.val = 33 := by
  unfold OPERATOR_OPTIONAL_TAG
  rfl

theorem delete_operand_priority : OPERATOR_DELETE_OPERAND.val = 34 := by
  unfold OPERATOR_DELETE_OPERAND
  rfl

theorem delete_private_priority : OPERATOR_DELETE_PRIVATE.val = 35 := by
  unfold OPERATOR_DELETE_PRIVATE
  rfl

theorem operators_spec {env : Full.CheckEnv} {v : Full.Visit}
    {slots : check.operator.Slots} (rel : slots.Rel env v) :
    Implements env v Full.OperatorCheck.entries (operators slots) := by
  have mixed := record_slot (p := OPERATOR_COALESCING) (env := env) (v := v)
    (c := Full.OperatorCheck.coalescing)
    (by rw [coalescing_priority]; exact Full.OperatorCheck.coalescing_index) rel.coalesce
  have tag := record_slot (p := OPERATOR_OPTIONAL_TAG) (env := env) (v := v)
    (c := Full.OperatorCheck.optionalTag)
    (by rw [optional_tag_priority]; exact Full.OperatorCheck.tag_index) rel.tag
  have operand := record_slot (p := OPERATOR_DELETE_OPERAND) (env := env) (v := v)
    (c := Full.OperatorCheck.deleteOperand)
    (by rw [delete_operand_priority]; exact Full.OperatorCheck.operand_index) rel.operand
  have priv := record_slot (p := OPERATOR_DELETE_PRIVATE) (env := env) (v := v)
    (c := Full.OperatorCheck.deletePrivate)
    (by rw [delete_private_priority]; exact Full.OperatorCheck.private_index) rel.property
  have combined := mixed.append (tag.append (operand.append priv))
  rw [coalescing_priority, optional_tag_priority, delete_operand_priority,
    delete_private_priority] at combined
  intro b a previous
  rw [operators]
  exact combined previous

end seedbed_typescript.parser.full.checked
