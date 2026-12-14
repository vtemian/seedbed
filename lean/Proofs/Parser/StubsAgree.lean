import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  t_primary : ∀ b, RuleSpec st toks src .t_primary target.parse_t_primary b
  t_lookahead : ∀ b, RuleSpec st toks src .t_lookahead target.parse_t_lookahead b
  assignment : ∀ b, RuleSpec st toks src .assignment statement.parse_assignment b
  type_alias : ∀ b, RuleSpec st toks src .type_alias statement.parse_type_alias b
  return_stmt : ∀ b, RuleSpec st toks src .return_stmt statement.parse_return_stmt b
  import_stmt : ∀ b, RuleSpec st toks src .import_stmt statement.parse_import_stmt b
  del_stmt : ∀ b, RuleSpec st toks src .del_stmt statement.parse_del_stmt b
  yield_stmt : ∀ b, RuleSpec st toks src .yield_stmt statement.parse_yield_stmt b
  assert_stmt : ∀ b, RuleSpec st toks src .assert_stmt statement.parse_assert_stmt b
  break_stmt : ∀ b, RuleSpec st toks src .break_stmt statement.parse_break_stmt b
  continue_stmt : ∀ b, RuleSpec st toks src .continue_stmt statement.parse_continue_stmt b
  global_stmt : ∀ b, RuleSpec st toks src .global_stmt statement.parse_global_stmt b
  nonlocal_stmt : ∀ b, RuleSpec st toks src .nonlocal_stmt statement.parse_nonlocal_stmt b
  compound_stmt : ∀ b, StmtSpec st toks src .compound_stmt statement.parse_compound_stmt b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  t_primary := stub_rule_spec toks src .t_primary rfl target.parse_t_primary
    (fun _ _ _ _ => by simp [target.parse_t_primary, not_yet, no_match])
  t_lookahead := stub_rule_spec toks src .t_lookahead rfl target.parse_t_lookahead
    (fun _ _ _ _ => by simp [target.parse_t_lookahead, not_yet, no_match])
  assignment := stub_rule_spec toks src .assignment rfl statement.parse_assignment
    (fun _ _ _ _ => by simp [statement.parse_assignment, not_yet, no_match])
  type_alias := stub_rule_spec toks src .type_alias rfl statement.parse_type_alias
    (fun _ _ _ _ => by simp [statement.parse_type_alias, not_yet, no_match])
  return_stmt := stub_rule_spec toks src .return_stmt rfl statement.parse_return_stmt
    (fun _ _ _ _ => by simp [statement.parse_return_stmt, not_yet, no_match])
  import_stmt := stub_rule_spec toks src .import_stmt rfl statement.parse_import_stmt
    (fun _ _ _ _ => by simp [statement.parse_import_stmt, not_yet, no_match])
  del_stmt := stub_rule_spec toks src .del_stmt rfl statement.parse_del_stmt
    (fun _ _ _ _ => by simp [statement.parse_del_stmt, not_yet, no_match])
  yield_stmt := stub_rule_spec toks src .yield_stmt rfl statement.parse_yield_stmt
    (fun _ _ _ _ => by simp [statement.parse_yield_stmt, not_yet, no_match])
  assert_stmt := stub_rule_spec toks src .assert_stmt rfl statement.parse_assert_stmt
    (fun _ _ _ _ => by simp [statement.parse_assert_stmt, not_yet, no_match])
  break_stmt := stub_rule_spec toks src .break_stmt rfl statement.parse_break_stmt
    (fun _ _ _ _ => by simp [statement.parse_break_stmt, not_yet, no_match])
  continue_stmt := stub_rule_spec toks src .continue_stmt rfl statement.parse_continue_stmt
    (fun _ _ _ _ => by simp [statement.parse_continue_stmt, not_yet, no_match])
  global_stmt := stub_rule_spec toks src .global_stmt rfl statement.parse_global_stmt
    (fun _ _ _ _ => by simp [statement.parse_global_stmt, not_yet, no_match])
  nonlocal_stmt := stub_rule_spec toks src .nonlocal_stmt rfl statement.parse_nonlocal_stmt
    (fun _ _ _ _ => by simp [statement.parse_nonlocal_stmt, not_yet, no_match])
  compound_stmt := stub_stmt_spec toks src .compound_stmt rfl statement.parse_compound_stmt
    (fun _ _ _ _ => by simp [statement.parse_compound_stmt, not_yet, no_match])

end seedbed_python.parser
