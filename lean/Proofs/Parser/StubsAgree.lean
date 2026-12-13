import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where
  strings : ∀ b, RuleSpec st toks src .strings expression.parse_strings b
  tuple : ∀ b, RuleSpec st toks src .tuple expression.parse_tuple b
  genexp : ∀ b, RuleSpec st toks src .genexp expression.parse_genexp b
  list : ∀ b, RuleSpec st toks src .list expression.parse_list b
  listcomp : ∀ b, RuleSpec st toks src .listcomp expression.parse_listcomp b
  dict : ∀ b, RuleSpec st toks src .dict expression.parse_dict b
  set : ∀ b, RuleSpec st toks src .set expression.parse_set b
  dictcomp : ∀ b, RuleSpec st toks src .dictcomp expression.parse_dictcomp b
  setcomp : ∀ b, RuleSpec st toks src .setcomp expression.parse_setcomp b
  yield_expr : ∀ b, RuleSpec st toks src .yield_expr expression.parse_yield_expr b
  lambdef : ∀ b, RuleSpec st toks src .lambdef expression.parse_lambdef b
  slices : ∀ b, RuleSpec st toks src .slices expression.parse_slices b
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
  compare_op_bitwise_or_pair : ∀ b,
    PairSpec st toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair b
  arguments : ∀ b, ArgsSpec st toks src .arguments expression.parse_arguments b

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where
  strings := stub_rule_spec toks src .strings rfl expression.parse_strings
    (fun _ _ _ _ => by simp [expression.parse_strings, not_yet, no_match])
  tuple := stub_rule_spec toks src .tuple rfl expression.parse_tuple
    (fun _ _ _ _ => by simp [expression.parse_tuple, not_yet, no_match])
  genexp := stub_rule_spec toks src .genexp rfl expression.parse_genexp
    (fun _ _ _ _ => by simp [expression.parse_genexp, not_yet, no_match])
  list := stub_rule_spec toks src .list rfl expression.parse_list
    (fun _ _ _ _ => by simp [expression.parse_list, not_yet, no_match])
  listcomp := stub_rule_spec toks src .listcomp rfl expression.parse_listcomp
    (fun _ _ _ _ => by simp [expression.parse_listcomp, not_yet, no_match])
  dict := stub_rule_spec toks src .dict rfl expression.parse_dict
    (fun _ _ _ _ => by simp [expression.parse_dict, not_yet, no_match])
  set := stub_rule_spec toks src .set rfl expression.parse_set
    (fun _ _ _ _ => by simp [expression.parse_set, not_yet, no_match])
  dictcomp := stub_rule_spec toks src .dictcomp rfl expression.parse_dictcomp
    (fun _ _ _ _ => by simp [expression.parse_dictcomp, not_yet, no_match])
  setcomp := stub_rule_spec toks src .setcomp rfl expression.parse_setcomp
    (fun _ _ _ _ => by simp [expression.parse_setcomp, not_yet, no_match])
  yield_expr := stub_rule_spec toks src .yield_expr rfl expression.parse_yield_expr
    (fun _ _ _ _ => by simp [expression.parse_yield_expr, not_yet, no_match])
  lambdef := stub_rule_spec toks src .lambdef rfl expression.parse_lambdef
    (fun _ _ _ _ => by simp [expression.parse_lambdef, not_yet, no_match])
  slices := stub_rule_spec toks src .slices rfl expression.parse_slices
    (fun _ _ _ _ => by simp [expression.parse_slices, not_yet, no_match])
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
  compare_op_bitwise_or_pair :=
    stub_pair_spec toks src .compare_op_bitwise_or_pair rfl expression.parse_compare_op_bitwise_or_pair
      (fun _ _ _ _ => by simp [expression.parse_compare_op_bitwise_or_pair, not_yet, no_match])
  arguments := stub_args_spec toks src .arguments rfl expression.parse_arguments
    (fun _ _ _ _ => by simp [expression.parse_arguments, not_yet, no_match])

end seedbed_python.parser
