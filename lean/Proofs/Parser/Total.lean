import Proofs.Parser.TotalB
import Proofs.Parser.WithItemTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem allD (toks : alloc.vec.Vec token.Token) (hr : Room toks) : ∀ n (b : Usize), b.val = n → AllD toks b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    have ih' : ∀ b' : Usize, b'.val < b.val → AllD toks b' := fun b' h => ih b'.val (hb ▸ h) b' rfl
    exact {
      parse_star_expressions := parse_star_expressions_total toks b hr ih',
      parse_star_expression := parse_star_expression_total toks b hr ih',
      parse_expression := parse_expression_total toks b hr ih',
      conditional := conditional_total toks b hr ih',
      parse_named_expression := parse_named_expression_total toks b hr ih',
      parse_assignment_expression := parse_assignment_expression_total toks b hr ih',
      parse_disjunction := parse_disjunction_total toks b hr ih',
      parse_conjunction := parse_conjunction_total toks b hr ih',
      parse_inversion := parse_inversion_total toks b hr ih',
      unary := unary_total toks b hr ih',
      parse_comparison := parse_comparison_total toks b hr ih',
      parse_bitwise_or := parse_bitwise_or_total toks b hr ih',
      parse_bitwise_xor := parse_bitwise_xor_total toks b hr ih',
      parse_bitwise_and := parse_bitwise_and_total toks b hr ih',
      parse_shift_expr := parse_shift_expr_total toks b hr ih',
      parse_sum := parse_sum_total toks b hr ih',
      parse_term := parse_term_total toks b hr ih',
      parse_factor := parse_factor_total toks b hr ih',
      parse_power := parse_power_total toks b hr ih',
      parse_await_primary := parse_await_primary_total toks b hr ih',
      parse_primary := parse_primary_total toks b hr ih',
      parse_atom := parse_atom_total toks b hr ih',
      parse_group := parse_group_total toks b hr ih',
      parse_yield_expr := parse_yield_expr_total toks b hr ih',
      parse_tuple := parse_tuple_total toks b hr ih',
      parse_list := parse_list_total toks b hr ih',
      parse_set := parse_set_total toks b hr ih',
      parse_slices := parse_slices_total toks b hr ih',
      parse_slice := parse_slice_total toks b hr ih',
      parse_dict := parse_dict_total toks b hr ih',
      parse_double_starred_kvpairs := parse_double_starred_kvpairs_total toks b hr ih',
      parse_double_starred_kvpair := parse_double_starred_kvpair_total toks b hr ih',
      parse_kvpair := parse_kvpair_total toks b hr ih',
      parse_star_named_expression := parse_star_named_expression_total toks b hr ih',
      parse_star_named_expressions := parse_star_named_expressions_total toks b hr ih',
      parse_genexp := parse_genexp_total toks b hr ih',
      parse_listcomp := parse_listcomp_total toks b hr ih',
      parse_setcomp := parse_setcomp_total toks b hr ih',
      parse_dictcomp := parse_dictcomp_total toks b hr ih',
      parse_for_if_clauses := parse_for_if_clauses_total toks b hr ih',
      parse_for_if_clause := parse_for_if_clause_total toks b hr ih',
      parse_args := parse_args_total toks b hr ih',
      parse_kwargs := parse_kwargs_total toks b hr ih',
      parse_starred_expression := parse_starred_expression_total toks b hr ih',
      parse_kwarg_or_starred := parse_kwarg_or_starred_total toks b hr ih',
      parse_kwarg_or_double_starred := parse_kwarg_or_double_starred_total toks b hr ih',
      parse_arguments := parse_arguments_total toks b hr ih',
      parse_lambdef := parse_lambdef_total toks b hr ih',
      parse_lambda_params := parse_lambda_params_total toks b hr ih',
      parse_lambda_parameters := parse_lambda_parameters_total toks b hr ih',
      parse_lambda_slash_with_default := parse_lambda_slash_with_default_total toks b hr ih',
      parse_lambda_star_etc := parse_lambda_star_etc_total toks b hr ih',
      parse_lambda_param_with_default := parse_lambda_param_with_default_total toks b hr ih',
      parse_lambda_param_maybe_default := parse_lambda_param_maybe_default_total toks b hr ih',
      parse_default := parse_default_total toks b hr ih',
      parse_star_targets := parse_star_targets_total toks b hr ih',
      parse_star_targets_list_seq := parse_star_targets_list_seq_total toks b hr ih',
      parse_star_targets_tuple_seq := parse_star_targets_tuple_seq_total toks b hr ih',
      parse_star_target := parse_star_target_total toks b hr ih',
      parse_target_with_star_atom := parse_target_with_star_atom_total toks b hr ih',
      parse_star_atom := parse_star_atom_total toks b hr ih',
      parse_t_primary := parse_t_primary_total toks b hr ih',
      parse_t_lookahead := parse_t_lookahead_total toks b hr ih',
      parse_single_target := parse_single_target_total toks b hr ih',
      parse_single_subscript_attribute_target := parse_single_subscript_attribute_target_total toks b hr ih',
      parse_del_targets := parse_del_targets_total toks b hr ih',
      parse_del_target := parse_del_target_total toks b hr ih',
      parse_del_t_atom := parse_del_t_atom_total toks b hr ih',
      parse_simple_stmt := parse_simple_stmt_total toks b hr ih',
      parse_raise_stmt := parse_raise_stmt_total toks b hr ih',
      parse_assignment := parse_assignment_total toks b hr ih',
      parse_return_stmt := parse_return_stmt_total toks b hr ih',
      parse_break_stmt := parse_break_stmt_total toks b hr ih',
      parse_continue_stmt := parse_continue_stmt_total toks b hr ih',
      parse_del_stmt := parse_del_stmt_total toks b hr ih',
      parse_yield_stmt := parse_yield_stmt_total toks b hr ih',
      parse_assert_stmt := parse_assert_stmt_total toks b hr ih',
      parse_type_alias := parse_type_alias_total toks b hr ih',
      parse_import_stmt := parse_import_stmt_total toks b hr ih',
      parse_import_name := parse_import_name_total toks b hr ih',
      parse_import_from := parse_import_from_total toks b hr ih',
      parse_import_from_targets := parse_import_from_targets_total toks b hr ih',
      parse_import_from_as_names := parse_import_from_as_names_total toks b hr ih',
      parse_import_from_as_name := parse_import_from_as_name_total toks b hr ih',
      parse_dotted_as_names := parse_dotted_as_names_total toks b hr ih',
      parse_dotted_as_name := parse_dotted_as_name_total toks b hr ih',
      parse_dotted_name := parse_dotted_name_total toks b hr ih',
      parse_type_params := parse_type_params_total toks b hr ih',
      parse_type_param_seq := parse_type_param_seq_total toks b hr ih',
      parse_type_param := parse_type_param_total toks b hr ih',
      parse_type_param_bound := parse_type_param_bound_total toks b hr ih',
      parse_type_param_default := parse_type_param_default_total toks b hr ih',
      parse_type_param_starred_default := parse_type_param_starred_default_total toks b hr ih',
      parse_literal_pattern := parse_literal_pattern_total toks b hr ih',
      parse_literal_expr := parse_literal_expr_total toks b hr ih',
      parse_complex_number := parse_complex_number_total toks b hr ih',
      parse_signed_number := parse_signed_number_total toks b hr ih',
      parse_signed_real_number := parse_signed_real_number_total toks b hr ih',
      parse_real_number := parse_real_number_total toks b hr ih',
      parse_imaginary_number := parse_imaginary_number_total toks b hr ih',
      parse_subject_expr := parse_subject_expr_total toks b hr ih',
      parse_guard := parse_guard_total toks b hr ih',
      parse_patterns := parse_patterns_total toks b hr ih',
      parse_pattern := parse_pattern_total toks b hr ih',
      parse_as_pattern := parse_as_pattern_total toks b hr ih',
      parse_or_pattern := parse_or_pattern_total toks b hr ih',
      parse_closed_pattern := parse_closed_pattern_total toks b hr ih',
      parse_capture_pattern := parse_capture_pattern_total toks b hr ih',
      parse_pattern_capture_target := parse_pattern_capture_target_total toks b hr ih',
      parse_wildcard_pattern := parse_wildcard_pattern_total toks b hr ih',
      parse_value_pattern := parse_value_pattern_total toks b hr ih',
      parse_attr := parse_attr_total toks b hr ih',
      parse_name_or_attr := parse_name_or_attr_total toks b hr ih',
      parse_group_pattern := parse_group_pattern_total toks b hr ih',
      parse_sequence_pattern := parse_sequence_pattern_total toks b hr ih',
      parse_open_sequence_pattern := parse_open_sequence_pattern_total toks b hr ih',
      parse_maybe_sequence_pattern := parse_maybe_sequence_pattern_total toks b hr ih',
      parse_maybe_star_pattern := parse_maybe_star_pattern_total toks b hr ih',
      parse_star_pattern := parse_star_pattern_total toks b hr ih',
      parse_mapping_pattern := parse_mapping_pattern_total toks b hr ih',
      parse_items_pattern := parse_items_pattern_total toks b hr ih',
      parse_key_value_pattern := parse_key_value_pattern_total toks b hr ih',
      parse_double_star_pattern := parse_double_star_pattern_total toks b hr ih',
      parse_class_pattern := parse_class_pattern_total toks b hr ih',
      parse_positional_patterns := parse_positional_patterns_total toks b hr ih',
      parse_keyword_patterns := parse_keyword_patterns_total toks b hr ih',
      parse_keyword_pattern := parse_keyword_pattern_total toks b hr ih',
      parse_compare_op_bitwise_or_pair := parse_compare_op_bitwise_or_pair_total toks b hr ih',
      compare_pair := fun src s pos which hg hp => compare_pair_total toks b hr ih' src s pos which hg hp,
      parse_strings := parse_strings_total toks b hr ih',
      parse_annotated_rhs := parse_annotated_rhs_total toks b hr ih',
      parse_fstring := parse_fstring_total toks b hr ih',
      parse_fstring_middle := parse_fstring_middle_total toks b hr ih',
      parse_fstring_replacement_field := parse_fstring_replacement_field_total toks b hr ih',
      parse_fstring_full_format_spec := parse_fstring_full_format_spec_total toks b hr ih',
      parse_fstring_format_spec := parse_fstring_format_spec_total toks b hr ih',
      parse_tstring := parse_tstring_total toks b hr ih',
      parse_tstring_middle := parse_tstring_middle_total toks b hr ih',
      parse_tstring_replacement_field := parse_tstring_replacement_field_total toks b hr ih',
      parse_tstring_full_format_spec := parse_tstring_full_format_spec_total toks b hr ih',
      parse_tstring_format_spec := parse_tstring_format_spec_total toks b hr ih',
      parse_tstring_format_spec_replacement_field := parse_tstring_format_spec_replacement_field_total toks b hr ih',
      parse_with_item := parse_with_item_total toks b hr ih' }

structure Returns (toks : alloc.vec.Vec token.Token) (b : Usize) : Prop where
  parse_star_expressions : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  conditional : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.conditional src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_named_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assignment_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_assignment_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_disjunction : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_disjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_conjunction : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_conjunction src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_inversion : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_inversion src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  unary : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Unary), Good toks s →
    pos.val ≤ toks.val.length → expression.unary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_comparison : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_comparison src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_or : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_or src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_xor : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_xor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_bitwise_and : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_bitwise_and src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_shift_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_shift_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_sum : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_sum src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_term : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_term src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_factor : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_factor src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_power : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_power src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_await_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_await_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_group : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_group src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_yield_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_yield_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_list : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_set : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_set src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_slices : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_slices src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_slice : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_slice src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dict : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_dict src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_double_starred_kvpairs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_double_starred_kvpairs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_double_starred_kvpair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_double_starred_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_kvpair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → display.parse_kvpair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_star_named_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_named_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_named_expressions : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_star_named_expressions src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_genexp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_genexp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_listcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_listcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_setcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_setcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dictcomp : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_dictcomp src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_for_if_clauses : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → comprehension.parse_for_if_clauses src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_for_if_clause : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → comprehension.parse_for_if_clause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_args : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_args src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  parse_kwargs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwargs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  parse_starred_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_starred_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_kwarg_or_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwarg_or_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_kwarg_or_double_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.parse_kwarg_or_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_arguments : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_lambdef : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_lambdef src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_lambda_params : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_lambda_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_lambda_slash_with_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_slash_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz slashSz toks pos r ⦄
  parse_lambda_star_etc : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄
  parse_lambda_param_with_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_param_with_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄
  parse_lambda_param_maybe_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parse_lambda_param_maybe_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄
  parse_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → parameter.parse_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_simple_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_simple_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_raise_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_raise_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assignment : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_return_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_return_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_break_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_break_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_continue_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_continue_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_del_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_del_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_yield_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_yield_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_assert_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_assert_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_alias : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_type_alias src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  assert_message : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.assert_message src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  type_alias_statement : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.type_alias_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_stmt : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_import_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_from : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_import_from_targets : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_import_from_as_names : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from_as_names src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_import_from_as_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_import_from_as_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dotted_as_names : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_dotted_as_names src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_dotted_as_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_dotted_as_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_dotted_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.parse_dotted_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  import_from_module : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.import_from_module src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  import_from_dots : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.import_from_dots src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  targets_parenthesised : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.targets_parenthesised src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  targets_plain : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.targets_plain src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  dotted_name_extend : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.dotted_name_extend src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  dotted_name_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → import.dotted_name_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_params : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_params src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_type_param_seq : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_type_param : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_param_bound : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_bound src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_param_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_type_param_starred_default : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.parse_type_param_starred_default src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_literal_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_literal_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_literal_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_literal_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_complex_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_complex_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_signed_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_signed_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_signed_real_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_signed_real_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_real_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_real_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_imaginary_number : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_imaginary_number src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_subject_expr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_subject_expr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_guard : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_guard src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_patterns : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_as_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_as_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_or_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_or_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_closed_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_closed_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_capture_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_capture_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_pattern_capture_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_pattern_capture_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_wildcard_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_wildcard_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_value_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_value_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_attr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_name_or_attr : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_name_or_attr src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_group_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_group_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_sequence_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_open_sequence_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_open_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_maybe_sequence_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_maybe_sequence_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_maybe_star_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_maybe_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  attr_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.attr_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  type_var : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.type_var src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  type_var_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.type_var_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  param_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → type_param.param_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  signed_number_alone : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.signed_number_alone src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  literal_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.literal_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  complex : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : pattern.Complex), Good toks s →
    pos.val ≤ toks.val.length → pattern.complex src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_mapping_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_mapping_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_items_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_items_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_key_value_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_key_value_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_double_star_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_double_star_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_class_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_class_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_positional_patterns : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_positional_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_keyword_patterns : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_keyword_patterns src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_keyword_pattern : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → pattern.parse_keyword_pattern src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_compare_op_bitwise_or_pair : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.parse_compare_op_bitwise_or_pair src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  compare_pair : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Compare), Good toks s →
    pos.val ≤ toks.val.length → expression.compare_pair src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  star_expressions_single : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.star_expressions_single src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  expression_without_walrus : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.expression_without_walrus src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bool_operand : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (op : tree.BoolOperator), Good toks s →
    pos.val ≤ toks.val.length → expression.bool_operand src s pos b op ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  compare : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.compare src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  binary_left : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary), Good toks s →
    pos.val ≤ toks.val.length → expression.binary_left src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  binary_right : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary), Good toks s →
    pos.val ≤ toks.val.length → expression.binary_right src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  power_operator : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.power_operator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  awaited : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.awaited src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  «attribute» : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.attribute src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  call_with_generator : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.call_with_generator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  call : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.call src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  subscript : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.subscript src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  atom_parenthesized : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.atom_parenthesized src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  group_inner : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.group_inner src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  yield_from : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.yield_from src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  yield_value : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.yield_value src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  expression_statement : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.expression_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  keyword_statement : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : statement.KeywordStatement), Good toks s →
    pos.val ≤ toks.val.length → statement.keyword_statement src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  raise_cause : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.raise_cause src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  separated_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : Separated), Good toks s →
    pos.val ≤ toks.val.length → separated_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  expression_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.expression_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  inversion_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.inversion_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  factor_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.factor_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  binary : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : expression.Binary), Good toks s →
    pos.val ≤ toks.val.length → expression.binary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  genexp_element : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.genexp_element src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  clause_after_for : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (is_async : U32), Good toks s →
    pos.val + 1 + (if is_async = 1#u32 then 1 else 0) ≤ toks.val.length → comprehension.clause_after_for src s pos b is_async ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_for_if_clause_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_for_if_clause_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_for_if_clause : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_for_if_clause src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_if_condition_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_if_condition_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_if_condition : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    comprehension.repeat_if_condition src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  argument_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.argument_item src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  named_or_plain_expression : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.named_or_plain_expression src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  trailing_keywords : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.trailing_keywords src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPairN toks (pos.val + 1) r ⦄
  slash_no_default_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.slash_no_default_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  slash_with_default_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.slash_with_default_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  plain_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.plain_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  defaulted_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.defaulted_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_parameters : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.star_parameters src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_with_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.star_with_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄
  star_without_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.star_without_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz starSz toks pos r ⦄
  param_default_then : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (follow : lambda.Follow), Good toks s →
    pos.val ≤ toks.val.length → lambda.param_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄
  param_maybe_default_then : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (follow : lambda.Follow), Good toks s →
    pos.val ≤ toks.val.length → lambda.param_maybe_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz zeroSz toks pos r ⦄
  slash_with_default_then : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (follow : lambda.Follow), Good toks s →
    pos.val ≤ toks.val.length → lambda.slash_with_default_then src s pos b follow ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitSz slashSz toks pos r ⦄
  parameters_tail : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.parameters_tail src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ v, r = .Ok v → pos.val ≤ v.«end».val ∧ v.«end».val ≤ toks.val.length ∧ v.names_with_default.val.length + starOptSz v.star_etc + pos.val ≤ v.«end».val ⦄
  optional_star_etc : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → lambda.optional_star_etc src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ v, r = .Ok v → pos.val ≤ v.«end».val ∧ v.«end».val ≤ toks.val.length ∧ starOptSz v.star_etc + pos.val ≤ v.«end».val ⦄
  repeat_param_with_default_loop : ∀ (src : Slice U8) (s : Parser) (q : lambda.PairSequence), Good toks s → NdpSeqOk toks q →
    lambda.repeat_param_with_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_param_with_default : ∀ (src : Slice U8) (s : Parser) (q : lambda.PairSequence), Good toks s → NdpSeqOk toks q →
    lambda.repeat_param_with_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_param_maybe_default_loop : ∀ (src : Slice U8) (s : Parser) (q : lambda.PairSequence), Good toks s → NdpSeqOk toks q →
    lambda.repeat_param_maybe_default_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_param_maybe_default : ∀ (src : Slice U8) (s : Parser) (q : lambda.PairSequence), Good toks s → NdpSeqOk toks q →
    lambda.repeat_param_maybe_default src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → NdpSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  positional_arguments : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.positional_arguments src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  keywords_only : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : argument.KeywordItem), Good toks s →
    pos.val ≤ toks.val.length → argument.keywords_only src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  starred_then_double_starred : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.starred_then_double_starred src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  double_starred_after : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (first : Hit argument.KeywordGather), Good toks s →
    pos.val ≤ first.«end».val → first.«end».val ≤ toks.val.length →
    first.value.starred.val.length + first.value.keywords.val.length + pos.val ≤ first.«end».val + 1 →
    argument.double_starred_after src s b first ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitPair toks pos r ⦄
  keyword_gather : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : argument.KeywordItem), Good toks s →
    pos.val ≤ toks.val.length → argument.keyword_gather src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitKw toks pos r ⦄
  keyword_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (which : argument.KeywordItem), Good toks s →
    pos.val ≤ toks.val.length → argument.keyword_item src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  named_keyword : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → argument.named_keyword src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_keywords_loop : ∀ (src : Slice U8) (s : Parser) (which : argument.KeywordItem) (q : argument.KeywordGather), Good toks s → KwSeqOk toks q →
    argument.repeat_keywords_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤ q'.«end».val + (q.starred.val.length + q.keywords.val.length) ⦄
  repeat_keywords : ∀ (src : Slice U8) (s : Parser) (which : argument.KeywordItem) (q : argument.KeywordGather), Good toks s → KwSeqOk toks q →
    argument.repeat_keywords src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → KwSeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.starred.val.length + q'.keywords.val.length + q.«end».val ≤ q'.«end».val + (q.starred.val.length + q.keywords.val.length) ⦄
  repeat_separated_loop : ∀ (src : Slice U8) (s : Parser) (which : Separated) (q : Sequence), Good toks s → SeqOk toks q →
    repeat_separated_loop src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  keyword_statements : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.keyword_statements src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  raise_with_exception : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.raise_with_exception src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_expression_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.star_expression_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  await_primary_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.await_primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  primary_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_separated : ∀ (src : Slice U8) (s : Parser) (which : Separated) (q : Sequence), Good toks s → SeqOk toks q →
    repeat_separated src s b which q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  bitwise_or_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.bitwise_or_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bitwise_xor_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.bitwise_xor_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bitwise_and_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.bitwise_and_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  shift_expr_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.shift_expr_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  sum_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.sum_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  term_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.term_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  simple_stmt_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.simple_stmt_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  bool_op : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (op : tree.BoolOperator), Good toks s →
    pos.val ≤ toks.val.length → expression.bool_op src s pos b op ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_expressions_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.star_expressions_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  disjunction_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.disjunction_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  conjunction_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.conjunction_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  memo_dispatch : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → memo_dispatch src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  memoized : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → memoized src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  grow_loop : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized) (best : Memo)
    (best_end : Usize), Good toks s → pos.val ≤ toks.val.length →
    MemoFits toks.val.length s.arena.nodes.val.length pos.val best →
    grow_loop src s pos b rule best best_end ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  grow : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → grow src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  left_recursive : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (rule : Memoized), Good toks s →
    pos.val ≤ toks.val.length → left_recursive src s pos b rule ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_targets : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_targets_list_seq : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_targets_list_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_star_targets_tuple_seq : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_targets_tuple_seq src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_star_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_target_with_star_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_target_with_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_star_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_star_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  single_star_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.single_star_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_targets_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.star_targets_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  starred_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.starred_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_target_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.star_target_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  subscript_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (ctx : tree.ExprContext), Good toks s →
    pos.val ≤ toks.val.length → target.subscript_target src s pos b ctx ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  target_with_star_atom_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.target_with_star_atom_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parenthesized_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parenthesized_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  tuple_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.tuple_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  list_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.list_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  star_targets_several : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.star_targets_several src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  star_targets_one_comma : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.star_targets_one_comma src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  repeat_star_target_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    target.repeat_star_target_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_star_target : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    target.repeat_star_target src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  parse_t_primary : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_t_primary src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_t_lookahead : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_t_lookahead src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitEnd toks pos r ⦄
  parse_single_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_single_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_single_subscript_attribute_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_single_subscript_attribute_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_del_targets : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_del_targets src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitLen toks pos r ⦄
  parse_del_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_del_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_del_t_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.parse_del_t_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  followed_by_lookahead : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.followed_by_lookahead src s pos b ⦃ _ s' => Good toks s' ∧ Grow s s' ⦄
  attribute_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize) (ctx : tree.ExprContext), Good toks s →
    pos.val ≤ toks.val.length → target.attribute_target src s pos b ctx ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  t_primary_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.t_primary_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  t_primary_attribute : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.t_primary_attribute src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  t_primary_subscript : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.t_primary_subscript src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  t_primary_generator : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.t_primary_generator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  t_primary_call : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.t_primary_call src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  t_primary_atom : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.t_primary_atom src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  single_target_group : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.single_target_group src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  del_target_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.del_target_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  del_parenthesized : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.del_parenthesized src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  del_tuple : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.del_tuple src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  del_list : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → target.del_list src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_del_target_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    target.repeat_del_target_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_del_target : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    target.repeat_del_target src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  parse_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_annotated_rhs : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parse_annotated_rhs src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_middle : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_full_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_fstring_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_fstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_middle : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_middle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_full_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_full_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_format_spec : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_format_spec src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parse_tstring_format_spec_replacement_field : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.parse_tstring_format_spec_replacement_field src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  string_part : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.string_part src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  atom_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → expression.atom_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  strings_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.strings_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  repeat_fstring_middle_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_fstring_middle_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_fstring_middle : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_fstring_middle src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_format_spec_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_format_spec_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_format_spec : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_format_spec src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_string_part_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q → NodesIn s q.items.val →
    string.repeat_string_part_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → PartsPost toks s' q q' ⦄
  repeat_string_part : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q → NodesIn s q.items.val →
    string.repeat_string_part src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → PartsPost toks s' q q' ⦄
  repeat_tstring_middle_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_middle_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_middle : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_middle src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_format_spec_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_format_spec_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_format_spec : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_format_spec src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_tstring : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    string.repeat_tstring src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  tstring_raw : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.tstring_raw src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  template_strings : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → string.template_strings src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  annotated_name : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.annotated_name src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  annotated_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.annotated_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  parenthesized_single_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.parenthesized_single_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  chained_assignment : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.chained_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  augmented_assignment : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.augmented_assignment src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  annotation_value : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → statement.annotation_value src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ v, r = .Ok v → pos.val ≤ v.2.val ∧ v.2.val ≤ toks.val.length ⦄
  repeat_assigned_target_loop : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    statement.repeat_assigned_target_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄
  repeat_assigned_target : ∀ (src : Slice U8) (s : Parser) (q : Sequence), Good toks s → SeqOk toks q →
    statement.repeat_assigned_target src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧ ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧ q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄

  parse_with_item : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.parse_with_item src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄
  with_item_target : ∀ (src : Slice U8) (s : Parser) (pos : Usize), Good toks s →
    pos.val ≤ toks.val.length → compound.with_item_target src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄

theorem parse_total (toks : alloc.vec.Vec token.Token) (hr : Room toks) (b : Usize) : Returns toks b := by
  have hD := allD toks hr b.val b rfl
  exact {
    parse_star_expressions := hD.parse_star_expressions,
    parse_star_expression := hD.parse_star_expression,
    parse_expression := hD.parse_expression,
    conditional := hD.conditional,
    parse_named_expression := hD.parse_named_expression,
    parse_assignment_expression := hD.parse_assignment_expression,
    parse_disjunction := hD.parse_disjunction,
    parse_conjunction := hD.parse_conjunction,
    parse_inversion := hD.parse_inversion,
    unary := hD.unary,
    parse_comparison := hD.parse_comparison,
    parse_bitwise_or := hD.parse_bitwise_or,
    parse_bitwise_xor := hD.parse_bitwise_xor,
    parse_bitwise_and := hD.parse_bitwise_and,
    parse_shift_expr := hD.parse_shift_expr,
    parse_sum := hD.parse_sum,
    parse_term := hD.parse_term,
    parse_factor := hD.parse_factor,
    parse_power := hD.parse_power,
    parse_await_primary := hD.parse_await_primary,
    parse_primary := hD.parse_primary,
    parse_atom := hD.parse_atom,
    parse_group := hD.parse_group,
    parse_yield_expr := hD.parse_yield_expr,
    parse_tuple := hD.parse_tuple,
    parse_list := hD.parse_list,
    parse_set := hD.parse_set,
    parse_slices := hD.parse_slices,
    parse_slice := hD.parse_slice,
    parse_dict := hD.parse_dict,
    parse_double_starred_kvpairs := hD.parse_double_starred_kvpairs,
    parse_double_starred_kvpair := hD.parse_double_starred_kvpair,
    parse_kvpair := hD.parse_kvpair,
    parse_star_named_expression := hD.parse_star_named_expression,
    parse_star_named_expressions := hD.parse_star_named_expressions,
    parse_genexp := hD.parse_genexp,
    parse_listcomp := hD.parse_listcomp,
    parse_setcomp := hD.parse_setcomp,
    parse_dictcomp := hD.parse_dictcomp,
    parse_for_if_clauses := hD.parse_for_if_clauses,
    parse_for_if_clause := hD.parse_for_if_clause,
    parse_args := hD.parse_args,
    parse_kwargs := hD.parse_kwargs,
    parse_starred_expression := hD.parse_starred_expression,
    parse_kwarg_or_starred := hD.parse_kwarg_or_starred,
    parse_kwarg_or_double_starred := hD.parse_kwarg_or_double_starred,
    parse_arguments := hD.parse_arguments,
    parse_lambdef := hD.parse_lambdef,
    parse_lambda_params := hD.parse_lambda_params,
    parse_lambda_parameters := hD.parse_lambda_parameters,
    parse_lambda_slash_with_default := hD.parse_lambda_slash_with_default,
    parse_lambda_star_etc := hD.parse_lambda_star_etc,
    parse_lambda_param_with_default := hD.parse_lambda_param_with_default,
    parse_lambda_param_maybe_default := hD.parse_lambda_param_maybe_default,
    parse_default := hD.parse_default,
    argument_item := fun src s pos hg hp => argument_item_total toks b src s pos hg hD hr hp,
    named_or_plain_expression := fun src s pos hg hp => named_or_plain_expression_total toks b src s pos hg hD hr hp,
    trailing_keywords := fun src s pos hg hp => trailing_keywords_total toks b src s pos hg hD hr hp,
    positional_arguments := fun src s pos hg hp => positional_arguments_total toks b src s pos hg hD hr hp,
    slash_no_default_parameters := fun src s pos hg hp => slash_no_default_parameters_total toks b src s pos hg hD hr hp,
    slash_with_default_parameters := fun src s pos hg hp => slash_with_default_parameters_total toks b src s pos hg hD hr hp,
    plain_parameters := fun src s pos hg hp => plain_parameters_total toks b src s pos hg hD hr hp,
    defaulted_parameters := fun src s pos hg hp => defaulted_parameters_total toks b src s pos hg hD hr hp,
    star_parameters := fun src s pos hg hp => star_parameters_total toks b src s pos hg hD hr hp,
    star_with_name := fun src s pos hg hp => star_with_name_total toks b src s pos hg hD hr hp,
    star_without_name := fun src s pos hg hp => star_without_name_total toks b src s pos hg hD hr hp,
    param_default_then := fun src s pos follow hg hp => param_default_then_total toks b src s pos follow hg hD hr hp,
    param_maybe_default_then := fun src s pos follow hg hp => param_maybe_default_then_total toks b src s pos follow hg hD hr hp,
    slash_with_default_then := fun src s pos follow hg hp => slash_with_default_then_total toks b src s pos follow hg hD hr hp,
    parameters_tail := fun src s pos hg hp => parameters_tail_total toks b src s pos hg hD hr hp,
    optional_star_etc := fun src s pos hg hp => optional_star_etc_total toks b src s pos hg hD hr hp,
    repeat_param_with_default_loop := fun src s q hg hq => repeat_param_with_default_loop_total toks b src s q hg hD hr hq,
    repeat_param_with_default := fun src s q hg hq => repeat_param_with_default_total toks b src s q hg hD hr hq,
    repeat_param_maybe_default_loop := fun src s q hg hq => repeat_param_maybe_default_loop_total toks b src s q hg hD hr hq,
    repeat_param_maybe_default := fun src s q hg hq => repeat_param_maybe_default_total toks b src s q hg hD hr hq,
    keywords_only := fun src s pos which hg hp => keywords_only_total toks b src s pos which hg hD hr hp,
    starred_then_double_starred := fun src s pos hg hp => starred_then_double_starred_total toks b src s pos hg hD hr hp,
    double_starred_after := fun src s pos first hg h1 h2 h3 => double_starred_after_total toks b src s pos first hg hD hr h1 h2 h3,
    keyword_gather := fun src s pos which hg hp => keyword_gather_total toks b src s pos which hg hD hr hp,
    keyword_item := fun src s pos which hg hp => keyword_item_total toks b src s pos which hg hD hr hp,
    named_keyword := fun src s pos hg hp => named_keyword_total toks b src s pos hg hD hr hp,
    repeat_keywords_loop := fun src s which q hg hq => repeat_keywords_loop_total toks b src s which q hg hD hr hq,
    repeat_keywords := fun src s which q hg hq => repeat_keywords_total toks b src s which q hg hD hr hq,
    genexp_element := fun src s pos hg hp => genexp_element_total toks b src s pos hg hD hr hp,
    clause_after_for := fun src s pos is_async hg hp => clause_after_for_total toks b src s pos is_async hg hD hr hp,
    repeat_for_if_clause_loop := fun src s q hg hq => repeat_for_if_clause_loop_total toks b src s q hg hD hr hq,
    repeat_for_if_clause := fun src s q hg hq => repeat_for_if_clause_total toks b src s q hg hD hr hq,
    repeat_if_condition_loop := fun src s q hg hq => repeat_if_condition_loop_total toks b src s q hg hD hr hq,
    repeat_if_condition := fun src s q hg hq => repeat_if_condition_total toks b src s q hg hD hr hq,
    parse_simple_stmt := hD.parse_simple_stmt,
    parse_raise_stmt := hD.parse_raise_stmt,
    parse_assignment := hD.parse_assignment,
    parse_return_stmt := hD.parse_return_stmt,
    parse_break_stmt := hD.parse_break_stmt,
    parse_continue_stmt := hD.parse_continue_stmt,
    parse_del_stmt := hD.parse_del_stmt,
    parse_yield_stmt := hD.parse_yield_stmt,
    parse_assert_stmt := hD.parse_assert_stmt,
    parse_type_alias := hD.parse_type_alias,
    assert_message := fun src s pos hg hp => assert_message_total toks b src s pos hg hD hr hp,
    type_alias_statement := fun src s pos hg hp => type_alias_statement_total toks b src s pos hg hD hr hp,
    parse_import_stmt := hD.parse_import_stmt,
    parse_import_name := hD.parse_import_name,
    parse_import_from := hD.parse_import_from,
    parse_import_from_targets := hD.parse_import_from_targets,
    parse_import_from_as_names := hD.parse_import_from_as_names,
    parse_import_from_as_name := hD.parse_import_from_as_name,
    parse_dotted_as_names := hD.parse_dotted_as_names,
    parse_dotted_as_name := hD.parse_dotted_as_name,
    parse_dotted_name := hD.parse_dotted_name,
    import_from_module := fun src s pos hg hp => import_from_module_total toks b src s pos hg hD hr hp,
    import_from_dots := fun src s pos hg hp => import_from_dots_total toks b src s pos hg hD hr hp,
    targets_parenthesised := fun src s pos hg hp => targets_parenthesised_total toks b src s pos hg hD hr hp,
    targets_plain := fun src s pos hg hp => targets_plain_total toks b src s pos hg hD hr hp,
    dotted_name_extend := fun src s pos hg hp => dotted_name_extend_total toks b src s pos hg hD hr hp,
    dotted_name_raw := fun src s pos hg hp => dotted_name_raw_total toks b src s pos hg hD hr hp,
    parse_type_params := hD.parse_type_params,
    parse_type_param_seq := hD.parse_type_param_seq,
    parse_type_param := hD.parse_type_param,
    parse_type_param_bound := hD.parse_type_param_bound,
    parse_type_param_default := hD.parse_type_param_default,
    parse_type_param_starred_default := hD.parse_type_param_starred_default,
    parse_literal_pattern := hD.parse_literal_pattern,
    parse_literal_expr := hD.parse_literal_expr,
    parse_complex_number := hD.parse_complex_number,
    parse_signed_number := hD.parse_signed_number,
    parse_signed_real_number := hD.parse_signed_real_number,
    parse_real_number := hD.parse_real_number,
    parse_imaginary_number := hD.parse_imaginary_number,
    parse_subject_expr := hD.parse_subject_expr,
    parse_guard := hD.parse_guard,
    parse_patterns := hD.parse_patterns,
    parse_pattern := hD.parse_pattern,
    parse_as_pattern := hD.parse_as_pattern,
    parse_or_pattern := hD.parse_or_pattern,
    parse_closed_pattern := hD.parse_closed_pattern,
    parse_capture_pattern := hD.parse_capture_pattern,
    parse_pattern_capture_target := hD.parse_pattern_capture_target,
    parse_wildcard_pattern := hD.parse_wildcard_pattern,
    parse_value_pattern := hD.parse_value_pattern,
    parse_attr := hD.parse_attr,
    parse_name_or_attr := hD.parse_name_or_attr,
    parse_group_pattern := hD.parse_group_pattern,
    parse_sequence_pattern := hD.parse_sequence_pattern,
    parse_open_sequence_pattern := hD.parse_open_sequence_pattern,
    parse_maybe_sequence_pattern := hD.parse_maybe_sequence_pattern,
    parse_maybe_star_pattern := hD.parse_maybe_star_pattern,
    parse_star_pattern := hD.parse_star_pattern,
    parse_mapping_pattern := hD.parse_mapping_pattern,
    parse_items_pattern := hD.parse_items_pattern,
    parse_key_value_pattern := hD.parse_key_value_pattern,
    parse_double_star_pattern := hD.parse_double_star_pattern,
    parse_class_pattern := hD.parse_class_pattern,
    parse_positional_patterns := hD.parse_positional_patterns,
    parse_keyword_patterns := hD.parse_keyword_patterns,
    parse_keyword_pattern := hD.parse_keyword_pattern,
    attr_raw := fun src s pos hg hp => attr_raw_total toks b src s pos hg hD hr hp,
    type_var := fun src s pos hg hp => type_var_total toks b src s pos hg hD hr hp,
    type_var_tuple := fun src s pos hg hp => type_var_tuple_total toks b src s pos hg hD hr hp,
    param_spec := fun src s pos hg hp => param_spec_total toks b src s pos hg hD hr hp,
    signed_number_alone := fun src s pos hg hp => signed_number_alone_total toks b src s pos hg hD hr hp,
    literal_strings := fun src s pos hg hp => literal_strings_total toks b src s pos hg hD hr hp,
    complex := fun src s pos which hg hp => complex_total toks b src s pos which hg hD hr hp,
    parse_compare_op_bitwise_or_pair := hD.parse_compare_op_bitwise_or_pair,
    compare_pair := hD.compare_pair,
    star_expressions_single := fun src s pos hg hp => star_expressions_single_total toks b src s pos hg hD hr hp,
    starred := fun src s pos hg hp => starred_total toks b src s pos hg hD hr hp,
    expression_without_walrus := fun src s pos hg hp => expression_without_walrus_total toks b src s pos hg hD hr hp,
    bool_operand := fun src s pos op hg hp => bool_operand_total toks b src s pos op hg hD hr hp,
    compare := fun src s pos hg hp => compare_total toks b src s pos hg hD hr hp,
    binary_left := fun src s pos which hg hp => binary_left_total toks b src s pos which hg hD hr hp,
    binary_right := fun src s pos which hg hp => binary_right_total toks b src s pos which hg hD hr hp,
    power_operator := fun src s pos hg hp => power_operator_total toks b src s pos hg hD hr hp,
    awaited := fun src s pos hg hp => awaited_total toks b src s pos hg hD hr hp,
    «attribute» := fun src s pos hg hp => attribute_total toks b src s pos hg hD hr hp,
    call_with_generator := fun src s pos hg hp => call_with_generator_total toks b src s pos hg hD hr hp,
    call := fun src s pos hg hp => call_total toks b src s pos hg hD hr hp,
    subscript := fun src s pos hg hp => subscript_total toks b src s pos hg hD hr hp,
    atom_parenthesized := fun src s pos hg hp => atom_parenthesized_total toks b src s pos hg hD hr hp,
    group_inner := fun src s pos hg hp => group_inner_total toks b src s pos hg hD hr hp,
    yield_from := fun src s pos hg hp => yield_from_total toks b src s pos hg hD hr hp,
    yield_value := fun src s pos hg hp => yield_value_total toks b src s pos hg hD hr hp,
    expression_statement := fun src s pos hg hp => expression_statement_total toks b src s pos hg hD hr hp,
    keyword_statement := fun src s pos which hg hp => keyword_statement_total toks b src s pos which hg hD hr hp,
    raise_cause := fun src s pos hg hp => raise_cause_total toks b src s pos hg hD hr hp,
    separated_item := fun src s pos which hg hp => separated_item_total toks b src s pos which hg hD hr hp,
    expression_raw := fun src s pos hg hp => expression_raw_total toks b src s pos hg hD hr hp,
    inversion_raw := fun src s pos hg hp => inversion_raw_total toks b src s pos hg hD hr hp,
    factor_raw := fun src s pos hg hp => factor_raw_total toks b src s pos hg hD hr hp,
    binary := fun src s pos which hg hp => binary_total toks b src s pos which hg hD hr hp,
    repeat_separated_loop := fun src s which q hg hq => repeat_separated_loop_total toks b src s which q hg hD hr hq,
    keyword_statements := fun src s pos hg hp => keyword_statements_total toks b src s pos hg hD hr hp,
    raise_with_exception := fun src s pos hg hp => raise_with_exception_total toks b src s pos hg hD hr hp,
    star_expression_raw := fun src s pos hg hp => star_expression_raw_total toks b src s pos hg hD hr hp,
    await_primary_raw := fun src s pos hg hp => await_primary_raw_total toks b src s pos hg hD hr hp,
    primary_raw := fun src s pos hg hp => primary_raw_total toks b src s pos hg hD hr hp,
    repeat_separated := fun src s which q hg hq => repeat_separated_total toks b src s which q hg hD hr hq,
    bitwise_or_raw := fun src s pos hg hp => bitwise_or_raw_total toks b src s pos hg hD hr hp,
    bitwise_xor_raw := fun src s pos hg hp => bitwise_xor_raw_total toks b src s pos hg hD hr hp,
    bitwise_and_raw := fun src s pos hg hp => bitwise_and_raw_total toks b src s pos hg hD hr hp,
    shift_expr_raw := fun src s pos hg hp => shift_expr_raw_total toks b src s pos hg hD hr hp,
    sum_raw := fun src s pos hg hp => sum_raw_total toks b src s pos hg hD hr hp,
    term_raw := fun src s pos hg hp => term_raw_total toks b src s pos hg hD hr hp,
    simple_stmt_raw := fun src s pos hg hp => simple_stmt_raw_total toks b src s pos hg hD hr hp,
    bool_op := fun src s pos op hg hp => bool_op_total toks b src s pos op hg hD hr hp,
    star_expressions_tuple := fun src s pos hg hp => star_expressions_tuple_total toks b src s pos hg hD hr hp,
    disjunction_raw := fun src s pos hg hp => disjunction_raw_total toks b src s pos hg hD hr hp,
    conjunction_raw := fun src s pos hg hp => conjunction_raw_total toks b src s pos hg hD hr hp,
    memo_dispatch := fun src s pos rule hg hp => memo_dispatch_total toks b src s pos rule hg hD hr hp,
    memoized := fun src s pos rule hg hp => memoized_total toks b src s pos rule hg hD hr hp,
    grow_loop := fun src s pos rule best best_end hg hp hbest =>
      grow_loop_total toks b src s pos rule best best_end hg hD hr hp hbest,
    grow := fun src s pos rule hg hp => grow_total toks b src s pos rule hg hD hr hp,
    parse_star_targets := hD.parse_star_targets,
    parse_star_targets_list_seq := hD.parse_star_targets_list_seq,
    parse_star_targets_tuple_seq := hD.parse_star_targets_tuple_seq,
    parse_star_target := hD.parse_star_target,
    parse_target_with_star_atom := hD.parse_target_with_star_atom,
    parse_star_atom := hD.parse_star_atom,
    parse_t_primary := hD.parse_t_primary,
    parse_t_lookahead := hD.parse_t_lookahead,
    parse_single_target := hD.parse_single_target,
    parse_single_subscript_attribute_target := hD.parse_single_subscript_attribute_target,
    parse_del_targets := hD.parse_del_targets,
    parse_del_target := hD.parse_del_target,
    parse_del_t_atom := hD.parse_del_t_atom,
    single_star_target := fun src s pos hg hp => single_star_target_total toks b src s pos hg hD hr hp,
    star_targets_tuple := fun src s pos hg hp => star_targets_tuple_total toks b src s pos hg hD hr hp,
    starred_target := fun src s pos hg hp => starred_target_total toks b src s pos hg hD hr hp,
    star_target_raw := fun src s pos hg hp => star_target_raw_total toks b src s pos hg hD hr hp,
    subscript_target := fun src s pos ctx hg hp => subscript_target_total toks b src s pos ctx hg hD hr hp,
    target_with_star_atom_raw := fun src s pos hg hp => target_with_star_atom_raw_total toks b src s pos hg hD hr hp,
    parenthesized_target := fun src s pos hg hp => parenthesized_target_total toks b src s pos hg hD hr hp,
    tuple_target := fun src s pos hg hp => tuple_target_total toks b src s pos hg hD hr hp,
    list_target := fun src s pos hg hp => list_target_total toks b src s pos hg hD hr hp,
    star_targets_several := fun src s pos hg hp => star_targets_several_total toks b src s pos hg hD hr hp,
    star_targets_one_comma := fun src s pos hg hp => star_targets_one_comma_total toks b src s pos hg hD hr hp,
    repeat_star_target_loop := fun src s q hg hq => repeat_star_target_loop_total toks b src s q hg hD hr hq,
    repeat_star_target := fun src s q hg hq => repeat_star_target_total toks b src s q hg hD hr hq,
    followed_by_lookahead := fun src s pos hg hp => followed_by_lookahead_total toks b src s pos hg hD hr hp,
    attribute_target := fun src s pos ctx hg hp => attribute_target_total toks b src s pos ctx hg hD hr hp,
    t_primary_raw := fun src s pos hg hp => t_primary_raw_total toks b src s pos hg hD hr hp,
    t_primary_attribute := fun src s pos hg hp => t_primary_attribute_total toks b src s pos hg hD hr hp,
    t_primary_subscript := fun src s pos hg hp => t_primary_subscript_total toks b src s pos hg hD hr hp,
    t_primary_generator := fun src s pos hg hp => t_primary_generator_total toks b src s pos hg hD hr hp,
    t_primary_call := fun src s pos hg hp => t_primary_call_total toks b src s pos hg hD hr hp,
    t_primary_atom := fun src s pos hg hp => t_primary_atom_total toks b src s pos hg hD hr hp,
    single_target_group := fun src s pos hg hp => single_target_group_total toks b src s pos hg hD hr hp,
    del_target_raw := fun src s pos hg hp => del_target_raw_total toks b src s pos hg hD hr hp,
    del_parenthesized := fun src s pos hg hp => del_parenthesized_total toks b src s pos hg hD hr hp,
    del_tuple := fun src s pos hg hp => del_tuple_total toks b src s pos hg hD hr hp,
    del_list := fun src s pos hg hp => del_list_total toks b src s pos hg hD hr hp,
    repeat_del_target_loop := fun src s q hg hq => repeat_del_target_loop_total toks b src s q hg hD hr hq,
    repeat_del_target := fun src s q hg hq => repeat_del_target_total toks b src s q hg hD hr hq,
    parse_strings := hD.parse_strings,
    parse_annotated_rhs := hD.parse_annotated_rhs,
    parse_fstring := hD.parse_fstring,
    parse_fstring_middle := hD.parse_fstring_middle,
    parse_fstring_replacement_field := hD.parse_fstring_replacement_field,
    parse_fstring_full_format_spec := hD.parse_fstring_full_format_spec,
    parse_fstring_format_spec := hD.parse_fstring_format_spec,
    parse_tstring := hD.parse_tstring,
    parse_tstring_middle := hD.parse_tstring_middle,
    parse_tstring_replacement_field := hD.parse_tstring_replacement_field,
    parse_tstring_full_format_spec := hD.parse_tstring_full_format_spec,
    parse_tstring_format_spec := hD.parse_tstring_format_spec,
    parse_tstring_format_spec_replacement_field := hD.parse_tstring_format_spec_replacement_field,
    string_part := fun src s pos hg hp => string_part_total toks b src s pos hg hD hr hp,
    atom_strings := fun src s pos hg hp => atom_strings_total toks b src s pos hg hD hr hp,
    strings_raw := fun src s pos hg hp => strings_raw_total toks b src s pos hg hD hr hp,
    repeat_fstring_middle_loop := fun src s q hg hq => repeat_fstring_middle_loop_total toks b src s q hg hD hr hq,
    repeat_fstring_middle := fun src s q hg hq => repeat_fstring_middle_total toks b src s q hg hD hr hq,
    repeat_format_spec_loop := fun src s q hg hq => repeat_format_spec_loop_total toks b src s q hg hD hr hq,
    repeat_format_spec := fun src s q hg hq => repeat_format_spec_total toks b src s q hg hD hr hq,
    repeat_string_part_loop := fun src s q hg hq hn => repeat_string_part_loop_total toks b src s q hg hD hr hq hn,
    repeat_string_part := fun src s q hg hq hn => repeat_string_part_total toks b src s q hg hD hr hq hn,
    repeat_tstring_middle_loop := fun src s q hg hq => repeat_tstring_middle_loop_total toks b src s q hg hD hr hq,
    repeat_tstring_middle := fun src s q hg hq => repeat_tstring_middle_total toks b src s q hg hD hr hq,
    repeat_tstring_format_spec_loop := fun src s q hg hq => repeat_tstring_format_spec_loop_total toks b src s q hg hD hr hq,
    repeat_tstring_format_spec := fun src s q hg hq => repeat_tstring_format_spec_total toks b src s q hg hD hr hq,
    repeat_tstring_loop := fun src s q hg hq => repeat_tstring_loop_total toks b src s q hg hD hr hq,
    repeat_tstring := fun src s q hg hq => repeat_tstring_total toks b src s q hg hD hr hq,
    tstring_raw := fun src s pos hg hp => tstring_raw_total toks b src s pos hg hD hr hp,
    template_strings := fun src s pos hg hp => template_strings_total toks b src s pos hg hD hr hp,
    annotated_name := fun src s pos hg hp => annotated_name_total toks b src s pos hg hD hr hp,
    annotated_target := fun src s pos hg hp => annotated_target_total toks b src s pos hg hD hr hp,
    parenthesized_single_target := fun src s pos hg hp => parenthesized_single_target_total toks b src s pos hg hD hr hp,
    chained_assignment := fun src s pos hg hp => chained_assignment_total toks b src s pos hg hD hr hp,
    augmented_assignment := fun src s pos hg hp => augmented_assignment_total toks b src s pos hg hD hr hp,
    annotation_value := fun src s pos hg hp => annotation_value_total toks b src s pos hg hD hr hp,
    repeat_assigned_target_loop := fun src s q hg hq => repeat_assigned_target_loop_total toks b src s q hg hD hr hq,
    repeat_assigned_target := fun src s q hg hq => repeat_assigned_target_total toks b src s q hg hD hr hq,
    left_recursive := fun src s pos rule hg hp => left_recursive_total toks b src s pos rule hg hD hr hp,
    parse_with_item := hD.parse_with_item,
    with_item_target := fun src s pos hg hp => with_item_target_total toks b src s pos hg hD hr hp }

end seedbed_python.parser
