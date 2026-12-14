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
  | .default => some Body.default
  | .star_targets => some Body.star_targets
  | .star_targets_list_seq => some Body.star_targets_list_seq
  | .star_targets_tuple_seq => some Body.star_targets_tuple_seq
  | .star_target => some Body.star_target
  | .target_with_star_atom => some Body.target_with_star_atom
  | .star_atom => some Body.star_atom
  | _ => none

def Rule.isStub (r : Rule) : Bool := r.written.isNone

def spine (stub : Rule → Peg Rule) (r : Rule) : Peg Rule :=
  match r.written with
  | some body => body
  | none => stub r

def noMatchBodies : Rule → Peg Rule := fun _ => Peg.never

theorem spine_body (r : Rule) : spine Rule.body r = r.body := by
  cases r <;> rfl

end Spec
