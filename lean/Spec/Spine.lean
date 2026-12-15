import Spec.Grammar

namespace Spec

def Rule.written : Rule → Option (Peg Rule)
  | .file => some Body.file
  | .statements => some Body.statements
  | .statement => some Body.statement
  | .simple_stmts => some Body.simple_stmts
  | .simple_stmt => some Body.simple_stmt
  | .pass_stmt => some Body.pass_stmt
  | .raise_stmt => some Body.raise_stmt
  | .expressions => some Body.expressions
  | .yield_expr => some Body.yield_expr
  | .star_expressions => some Body.star_expressions
  | .star_expression => some Body.star_expression
  | .star_named_expressions => some Body.star_named_expressions
  | .star_named_expression => some Body.star_named_expression
  | .expression => some Body.expression
  | .named_expression => some Body.named_expression
  | .assignment_expression => some Body.assignment_expression
  | .disjunction => some Body.disjunction
  | .conjunction => some Body.conjunction
  | .inversion => some Body.inversion
  | .comparison => some Body.comparison
  | .bitwise_or => some Body.bitwise_or
  | .bitwise_xor => some Body.bitwise_xor
  | .bitwise_and => some Body.bitwise_and
  | .shift_expr => some Body.shift_expr
  | .sum => some Body.sum
  | .term => some Body.term
  | .factor => some Body.factor
  | .power => some Body.power
  | .await_primary => some Body.await_primary
  | .primary => some Body.primary
  | .atom => some Body.atom
  | .group => some Body.group
  | .tuple => some Body.tuple
  | .list => some Body.list
  | .set => some Body.set
  | .slices => some Body.slices
  | .slice => some Body.slice
  | .dict => some Body.dict
  | .double_starred_kvpairs => some Body.double_starred_kvpairs
  | .double_starred_kvpair => some Body.double_starred_kvpair
  | .kvpair => some Body.kvpair
  | .for_if_clauses => some Body.for_if_clauses
  | .for_if_clause => some Body.for_if_clause
  | .listcomp => some Body.listcomp
  | .setcomp => some Body.setcomp
  | .genexp => some Body.genexp
  | .dictcomp => some Body.dictcomp
  | .arguments => some Body.arguments
  | .args => some Body.args
  | .kwargs => some Body.kwargs
  | .starred_expression => some Body.starred_expression
  | .kwarg_or_starred => some Body.kwarg_or_starred
  | .kwarg_or_double_starred => some Body.kwarg_or_double_starred
  | .compare_op_bitwise_or_pair => some Body.compare_op_bitwise_or_pair
  | .eq_bitwise_or => some Body.eq_bitwise_or
  | .noteq_bitwise_or => some Body.noteq_bitwise_or
  | .lte_bitwise_or => some Body.lte_bitwise_or
  | .lt_bitwise_or => some Body.lt_bitwise_or
  | .gte_bitwise_or => some Body.gte_bitwise_or
  | .gt_bitwise_or => some Body.gt_bitwise_or
  | .notin_bitwise_or => some Body.notin_bitwise_or
  | .in_bitwise_or => some Body.in_bitwise_or
  | .isnot_bitwise_or => some Body.isnot_bitwise_or
  | .is_bitwise_or => some Body.is_bitwise_or
  | .annotated_rhs => some Body.annotated_rhs
  | .assignment => some Body.assignment
  | .augassign => some Body.augassign
  | .return_stmt => some Body.return_stmt
  | .break_stmt => some Body.break_stmt
  | .continue_stmt => some Body.continue_stmt
  | .global_stmt => some Body.global_stmt
  | .nonlocal_stmt => some Body.nonlocal_stmt
  | .del_stmt => some Body.del_stmt
  | .yield_stmt => some Body.yield_stmt
  | .assert_stmt => some Body.assert_stmt
  | .type_alias => some Body.type_alias
  | .strings => some Body.strings
  | .string => some Body.string
  | .fstring => some Body.fstring
  | .fstring_middle => some Body.fstring_middle
  | .fstring_replacement_field => some Body.fstring_replacement_field
  | .fstring_conversion => some Body.fstring_conversion
  | .fstring_full_format_spec => some Body.fstring_full_format_spec
  | .fstring_format_spec => some Body.fstring_format_spec
  | .tstring => some Body.tstring
  | .tstring_middle => some Body.tstring_middle
  | .tstring_replacement_field => some Body.tstring_replacement_field
  | .tstring_full_format_spec => some Body.tstring_full_format_spec
  | .tstring_format_spec => some Body.tstring_format_spec
  | .tstring_format_spec_replacement_field => some Body.tstring_format_spec_replacement_field
  | .lambdef => some Body.lambdef
  | .lambda_params => some Body.lambda_params
  | .lambda_parameters => some Body.lambda_parameters
  | .lambda_slash_no_default => some Body.lambda_slash_no_default
  | .lambda_slash_with_default => some Body.lambda_slash_with_default
  | .lambda_star_etc => some Body.lambda_star_etc
  | .lambda_kwds => some Body.lambda_kwds
  | .lambda_param_no_default => some Body.lambda_param_no_default
  | .lambda_param_with_default => some Body.lambda_param_with_default
  | .lambda_param_maybe_default => some Body.lambda_param_maybe_default
  | .lambda_param => some Body.lambda_param
  | .params => some Body.params
  | .parameters => some Body.parameters
  | .slash_no_default => some Body.slash_no_default
  | .slash_with_default => some Body.slash_with_default
  | .star_etc => some Body.star_etc
  | .kwds => some Body.kwds
  | .param_no_default => some Body.param_no_default
  | .param_no_default_star_annotation => some Body.param_no_default_star_annotation
  | .param_with_default => some Body.param_with_default
  | .param_maybe_default => some Body.param_maybe_default
  | .param => some Body.param
  | .param_star_annotation => some Body.param_star_annotation
  | .annotation => some Body.annotation
  | .star_annotation => some Body.star_annotation
  | .default => some Body.default
  | .star_targets => some Body.star_targets
  | .star_targets_list_seq => some Body.star_targets_list_seq
  | .star_targets_tuple_seq => some Body.star_targets_tuple_seq
  | .star_target => some Body.star_target
  | .target_with_star_atom => some Body.target_with_star_atom
  | .star_atom => some Body.star_atom
  | .single_target => some Body.single_target
  | .single_subscript_attribute_target => some Body.single_subscript_attribute_target
  | .t_primary => some Body.t_primary
  | .t_lookahead => some Body.t_lookahead
  | .del_targets => some Body.del_targets
  | .del_target => some Body.del_target
  | .del_t_atom => some Body.del_t_atom
  | .import_stmt => some Body.import_stmt
  | .import_name => some Body.import_name
  | .import_from => some Body.import_from
  | .import_from_targets => some Body.import_from_targets
  | .import_from_as_names => some Body.import_from_as_names
  | .import_from_as_name => some Body.import_from_as_name
  | .dotted_as_names => some Body.dotted_as_names
  | .dotted_as_name => some Body.dotted_as_name
  | .dotted_name => some Body.dotted_name
  | .compound_stmt => some Body.compound_stmt
  | .block => some Body.block
  | .decorators => some Body.decorators
  | .if_stmt => some Body.if_stmt
  | .elif_stmt => some Body.elif_stmt
  | .else_block => some Body.else_block
  | .while_stmt => some Body.while_stmt
  | .for_stmt => some Body.for_stmt
  | .with_stmt => some Body.with_stmt
  | .with_item => some Body.with_item
  | .try_stmt => some Body.try_stmt
  | .except_block => some Body.except_block
  | .except_star_block => some Body.except_star_block
  | .finally_block => some Body.finally_block
  | .class_def => some Body.class_def
  | .class_def_raw => some Body.class_def_raw
  | .function_def => some Body.function_def
  | .function_def_raw => some Body.function_def_raw
  | .func_type_comment => some Body.func_type_comment
  | .type_params => some Body.type_params
  | .type_param_seq => some Body.type_param_seq
  | .type_param => some Body.type_param
  | .type_param_bound => some Body.type_param_bound
  | .type_param_default => some Body.type_param_default
  | .type_param_starred_default => some Body.type_param_starred_default
  | .literal_pattern => some Body.literal_pattern
  | .literal_expr => some Body.literal_expr
  | .complex_number => some Body.complex_number
  | .signed_number => some Body.signed_number
  | .signed_real_number => some Body.signed_real_number
  | .real_number => some Body.real_number
  | .imaginary_number => some Body.imaginary_number
  | .match_stmt => some Body.match_stmt
  | .subject_expr => some Body.subject_expr
  | .case_block => some Body.case_block
  | .guard => some Body.guard
  | .patterns => some Body.patterns
  | .pattern => some Body.pattern
  | .as_pattern => some Body.as_pattern
  | .or_pattern => some Body.or_pattern
  | .closed_pattern => some Body.closed_pattern
  | .capture_pattern
  | .pattern_capture_target | .wildcard_pattern | .value_pattern | .attr | .name_or_attr
  | .group_pattern | .sequence_pattern | .open_sequence_pattern | .maybe_sequence_pattern
  | .maybe_star_pattern | .star_pattern | .mapping_pattern | .items_pattern
  | .key_value_pattern | .double_star_pattern | .class_pattern | .positional_patterns
  | .keyword_patterns | .keyword_pattern => none

def Rule.isStub (r : Rule) : Bool := r.written.isNone

def spine (stub : Rule → Peg Rule) (r : Rule) : Peg Rule :=
  match r.written with
  | some body => body
  | none => stub r

def noMatchBodies : Rule → Peg Rule := fun _ => Peg.never

theorem spine_body (r : Rule) : spine Rule.body r = r.body := by
  cases r <;> rfl

end Spec
