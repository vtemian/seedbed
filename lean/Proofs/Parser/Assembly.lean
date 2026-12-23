import Proofs.Parser.Assign
import Proofs.Parser.Block
import Proofs.Parser.ElseBlock
import Proofs.Parser.DecoratorsRule
import Proofs.Parser.DefinitionComment
import Proofs.Parser.DefinitionFunctionRaw
import Proofs.Parser.DefinitionFunctionDef
import Proofs.Parser.DefinitionClassDef
import Proofs.Parser.DefinitionClassDefStep
import Proofs.Parser.IfRule
import Proofs.Parser.WhileRule
import Proofs.Parser.CompoundAlt
import Proofs.Parser.FinallyBlock
import Proofs.Parser.WithItem
import Proofs.Parser.ExceptBlock
import Proofs.Parser.ExceptStarBlock
import Proofs.Parser.ForStmtRule
import Proofs.Parser.WithStmtStep
import Proofs.Parser.TryStmtRule
import Proofs.Parser.AssignmentStep
import Proofs.Parser.AugassignSpec
import Proofs.Parser.BreakContinue
import Proofs.Parser.ReturnStmt
import Proofs.Parser.AwaitPrimary
import Proofs.Parser.AtomStep
import Proofs.Parser.BoolOp
import Proofs.Parser.Comparison
import Proofs.Parser.ListFile
import Proofs.Parser.ListStatement
import Proofs.Parser.ListStatements
import Proofs.Parser.PassStmt
import Proofs.Parser.Group
import Proofs.Parser.Expression
import Proofs.Parser.Factor
import Proofs.Parser.Inversion
import Proofs.Parser.NamedExpression
import Proofs.Parser.Power
import Proofs.Parser.PrimaryStep
import Proofs.Parser.SimpleStmt
import Proofs.Parser.Raise
import Proofs.Parser.Shift
import Proofs.Parser.StarExpression
import Proofs.Parser.SimpleStmts4
import Proofs.Parser.StarExpressionsStep
import Proofs.Parser.Sum
import Proofs.Parser.Term
import Proofs.Parser.Bitwise
import Proofs.Parser.PairCompare
import Proofs.Parser.ImportFrom
import Proofs.Parser.ImportDottedName
import Proofs.Parser.YieldExpr
import Proofs.Parser.Expressions
import Proofs.Parser.StarNamedExpression
import Proofs.Parser.StarNamedExpressions
import Proofs.Parser.SlicesRule
import Proofs.Parser.TupleRule
import Proofs.Parser.ListRule
import Proofs.Parser.ListCallee
import Proofs.Parser.KvDictRule
import Proofs.Parser.CompDict
import Proofs.Parser.CompForIfClause
import Proofs.Parser.StarredExpression
import Proofs.Parser.KwargRules
import Proofs.Parser.KwargsRule
import Proofs.Parser.ArgsRule
import Proofs.Parser.ArgumentsRule
import Proofs.Parser.AnnotatedRhs
import Proofs.Parser.FstringConversion
import Proofs.Parser.StringRule
import Proofs.Parser.FstringSpecs
import Proofs.Parser.FstringField
import Proofs.Parser.FstringFullStep
import Proofs.Parser.FstringWholeStep
import Proofs.Parser.StringsStep
import Proofs.Parser.TstringField
import Proofs.Parser.TstringFmtField
import Proofs.Parser.TstringFullStep
import Proofs.Parser.TstringWholeStep
import Proofs.Parser.TstringSpecs
import Proofs.Parser.ParamAnnotation
import Proofs.Parser.ParamKwds
import Proofs.Parser.ParamParamStar
import Proofs.Parser.ParamParametersRule
import Proofs.Parser.ParamStarEtc
import Proofs.Parser.ParamParam
import Proofs.Parser.ParamDefRules
import Proofs.Parser.ParamSlashWDFam
import Proofs.Parser.ParamParamsStep
import Proofs.Parser.ParamSlashNDFam
import Proofs.Parser.LambdaDef
import Proofs.Parser.LambdaDefaultStep
import Proofs.Parser.LambdaParamStep
import Proofs.Parser.LambdaNoDefaultStep
import Proofs.Parser.LambdaSlashRule
import Proofs.Parser.LambdaWithDefaultStep
import Proofs.Parser.LambdaMaybeStep
import Proofs.Parser.LambdaSlashDefRule
import Proofs.Parser.LambdaStarEtcRule
import Proofs.Parser.LambdaParametersRule
import Proofs.Parser.TypeParamRule
import Proofs.Parser.LambdaParamsStep
import Proofs.Parser.StarTargetsStep
import Proofs.Parser.StarTargetsListSeq
import Proofs.Parser.StarTargetsTupleSeq
import Proofs.Parser.StarTargetStep
import Proofs.Parser.StarTwsa
import Proofs.Parser.StarAtom
import Proofs.Parser.TLookahead
import Proofs.Parser.TPrimary
import Proofs.Parser.SingleTargetSub
import Proofs.Parser.SingleTarget
import Proofs.Parser.DelTAtom
import Proofs.Parser.DelTarget
import Proofs.Parser.DelTargets
import Proofs.Parser.DelTargetsSolid
import Proofs.Parser.DelStmt
import Proofs.Parser.YieldStmt
import Proofs.Parser.AssertStmt
import Proofs.Parser.GlobalStmtRule
import Proofs.Parser.TypeAliasAlt
import Proofs.Parser.MatchStmt
import Proofs.Parser.LiteralNumber
import Proofs.Parser.LiteralSigned
import Proofs.Parser.LiteralSignedReal
import Proofs.Parser.LiteralComplex
import Proofs.Parser.LiteralPatternStep
import Proofs.Parser.LiteralExprStep
import Proofs.Parser.SubjectExprStep
import Proofs.Parser.PatternClosed
import Proofs.Parser.PatternAlt
import Proofs.Parser.PatternAs
import Proofs.Parser.PatternOrAlt
import Proofs.Parser.PatternsStep
import Proofs.Parser.StarNamedSolid
import Proofs.Parser.AttrBase
import Proofs.Parser.AttrTail
import Proofs.Parser.RefThenSeeded
import Proofs.Parser.AttrDispatch
import Proofs.Parser.AttrSeeded
import Proofs.Parser.NameOrAttrStep
import Proofs.Parser.PatCaptureBase
import Proofs.Parser.PatCaptureInv
import Proofs.Parser.PatCapture
import Proofs.Parser.PatCaptureTarget
import Proofs.Parser.PatCaptureTargetStep
import Proofs.Parser.PatWildcard
import Proofs.Parser.PatValue
import Proofs.Parser.PatGroup
import Proofs.Parser.SequencePattern
import Proofs.Parser.DoubleStarPattern
import Proofs.Parser.KeyValuePattern
import Proofs.Parser.KeywordPatternAlt
import Proofs.Parser.PositionalPatterns
import Proofs.Parser.PatPairRules
import Proofs.Parser.PatMapRule
import Proofs.Parser.PatClassRule
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure AllSpec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) : Prop where
  file : FileSpec toks src parser.statement.parse_file b
  statements : ListSpec toks src .statements parser.statement.parse_statements b
  statement : ListSpec toks src .statement parser.statement.parse_statement b
  simple_stmts : ListSpec toks src .simple_stmts parser.statement.parse_simple_stmts b
  simple_stmt : RuleSpec toks src .simple_stmt parser.statement.parse_simple_stmt b
  raise_stmt : RuleSpec toks src .raise_stmt parser.statement.parse_raise_stmt b
  pass_stmt : RuleSpec toks src .pass_stmt parser.statement.parse_pass_stmt b
  star_expressions : RuleSpec toks src .star_expressions parser.expression.parse_star_expressions b
  star_expression : RuleSpec toks src .star_expression parser.expression.parse_star_expression b
  expression : RuleSpec toks src .expression parser.expression.parse_expression b
  disjunction : RuleSpec toks src .disjunction parser.expression.parse_disjunction b
  conjunction : RuleSpec toks src .conjunction parser.expression.parse_conjunction b
  inversion : RuleSpec toks src .inversion parser.expression.parse_inversion b
  comparison : RuleSpec toks src .comparison parser.expression.parse_comparison b
  bitwise_or : RuleSpec toks src .bitwise_or parser.expression.parse_bitwise_or b
  bitwise_xor : RuleSpec toks src .bitwise_xor parser.expression.parse_bitwise_xor b
  bitwise_and : RuleSpec toks src .bitwise_and parser.expression.parse_bitwise_and b
  shift_expr : RuleSpec toks src .shift_expr parser.expression.parse_shift_expr b
  sum : RuleSpec toks src .sum parser.expression.parse_sum b
  term : RuleSpec toks src .term parser.expression.parse_term b
  factor : RuleSpec toks src .factor parser.expression.parse_factor b
  power : RuleSpec toks src .power parser.expression.parse_power b
  await_primary : RuleSpec toks src .await_primary parser.expression.parse_await_primary b
  primary : RuleSpec toks src .primary parser.expression.parse_primary b
  atom : RuleSpec toks src .atom parser.expression.parse_atom b
  group : RuleSpec toks src .group parser.expression.parse_group b
  named_expression : RuleSpec toks src .named_expression parser.expression.parse_named_expression b
  assignment_expression : RuleSpec toks src .assignment_expression parser.expression.parse_assignment_expression b
  compare_op_bitwise_or_pair : PairSpec toks src .compare_op_bitwise_or_pair parser.expression.parse_compare_op_bitwise_or_pair b
  eq_bitwise_or : PairSpec toks src .eq_bitwise_or parser.expression.parse_eq_bitwise_or b
  noteq_bitwise_or : PairSpec toks src .noteq_bitwise_or parser.expression.parse_noteq_bitwise_or b
  lte_bitwise_or : PairSpec toks src .lte_bitwise_or parser.expression.parse_lte_bitwise_or b
  lt_bitwise_or : PairSpec toks src .lt_bitwise_or parser.expression.parse_lt_bitwise_or b
  gte_bitwise_or : PairSpec toks src .gte_bitwise_or parser.expression.parse_gte_bitwise_or b
  gt_bitwise_or : PairSpec toks src .gt_bitwise_or parser.expression.parse_gt_bitwise_or b
  notin_bitwise_or : PairSpec toks src .notin_bitwise_or parser.expression.parse_notin_bitwise_or b
  in_bitwise_or : PairSpec toks src .in_bitwise_or parser.expression.parse_in_bitwise_or b
  isnot_bitwise_or : PairSpec toks src .isnot_bitwise_or parser.expression.parse_isnot_bitwise_or b
  is_bitwise_or : PairSpec toks src .is_bitwise_or parser.expression.parse_is_bitwise_or b
  yield_expr : RuleSpec toks src .yield_expr parser.expression.parse_yield_expr b
  expressions : RuleSpec toks src .expressions parser.expression.parse_expressions b
  star_named_expression : RuleSpec toks src .star_named_expression parser.expression.parse_star_named_expression b
  star_named_expressions : ListSpec toks src .star_named_expressions parser.expression.parse_star_named_expressions b
  tuple : RuleSpec toks src .tuple parser.expression.parse_tuple b
  list : RuleSpec toks src .list parser.expression.parse_list b
  set : RuleSpec toks src .set parser.expression.parse_set b
  slices : RuleSpec toks src .slices parser.expression.parse_slices b
  slice : RuleSpec toks src .slice parser.display.parse_slice b
  dict : RuleSpec toks src .dict parser.expression.parse_dict b
  double_starred_kvpairs : SpecG toks src .double_starred_kvpairs parser.display.parse_double_starred_kvpairs b
  double_starred_kvpair : SpecG toks src .double_starred_kvpair parser.display.parse_double_starred_kvpair b
  kvpair : SpecG toks src .kvpair parser.display.parse_kvpair b
  genexp : RuleSpec toks src .genexp parser.expression.parse_genexp b
  listcomp : RuleSpec toks src .listcomp parser.expression.parse_listcomp b
  setcomp : RuleSpec toks src .setcomp parser.expression.parse_setcomp b
  dictcomp : RuleSpec toks src .dictcomp parser.expression.parse_dictcomp b
  for_if_clauses : ListSpec toks src .for_if_clauses parser.comprehension.parse_for_if_clauses b
  for_if_clause : RuleSpec toks src .for_if_clause parser.comprehension.parse_for_if_clause b
  starred_expression : RuleSpec toks src .starred_expression parser.argument.parse_starred_expression b
  kwarg_or_starred : RuleSpec toks src .kwarg_or_starred parser.argument.parse_kwarg_or_starred b
  kwarg_or_double_starred : RuleSpec toks src .kwarg_or_double_starred parser.argument.parse_kwarg_or_double_starred b
  kwargs : SpecG toks src .kwargs parser.argument.parse_kwargs b
  args : SpecG toks src .args parser.argument.parse_args b
  arguments : ArgsSpec toks src .arguments parser.expression.parse_arguments b
  annotated_rhs : RuleSpec toks src .annotated_rhs parser.statement.parse_annotated_rhs b
  fstring_conversion : RuleSpec toks src .fstring_conversion parser.string.parse_fstring_conversion b
  string : RuleSpec toks src .string parser.string.parse_string b
  fstring_format_spec : RuleSpec toks src .fstring_format_spec parser.string.parse_fstring_format_spec b
  fstring_middle : RuleSpec toks src .fstring_middle parser.string.parse_fstring_middle b
  fstring_replacement_field : RuleSpec toks src .fstring_replacement_field parser.string.parse_fstring_replacement_field b
  fstring_full_format_spec : RuleSpec toks src .fstring_full_format_spec parser.string.parse_fstring_full_format_spec b
  fstring : RuleSpec toks src .fstring parser.string.parse_fstring b
  strings : RuleSpec toks src .strings parser.string.parse_strings b
  tstring : RuleSpec toks src .tstring parser.string.parse_tstring b
  tstring_middle : RuleSpec toks src .tstring_middle parser.string.parse_tstring_middle b
  tstring_replacement_field : RuleSpec toks src .tstring_replacement_field parser.string.parse_tstring_replacement_field b
  tstring_full_format_spec : RuleSpec toks src .tstring_full_format_spec parser.string.parse_tstring_full_format_spec b
  tstring_format_spec : RuleSpec toks src .tstring_format_spec parser.string.parse_tstring_format_spec b
  tstring_format_spec_replacement_field : RuleSpec toks src .tstring_format_spec_replacement_field parser.string.parse_tstring_format_spec_replacement_field b
  lambdef : RuleSpec toks src .lambdef parser.expression.parse_lambdef b
  default : RuleSpec toks src .default parser.parameter.parse_default b
  lambda_params : RuleSpec toks src .lambda_params parser.lambda.parse_lambda_params b
  lambda_parameters : RuleSpec toks src .lambda_parameters parser.lambda.parse_lambda_parameters b
  lambda_slash_no_default : ListSpec toks src .lambda_slash_no_default parser.lambda.parse_lambda_slash_no_default b
  lambda_slash_with_default : SpecG toks src .lambda_slash_with_default parser.lambda.parse_lambda_slash_with_default b
  lambda_star_etc : SpecG toks src .lambda_star_etc parser.lambda.parse_lambda_star_etc b
  lambda_kwds : RuleSpec toks src .lambda_kwds parser.lambda.parse_lambda_kwds b
  lambda_param_no_default : RuleSpec toks src .lambda_param_no_default parser.lambda.parse_lambda_param_no_default b
  lambda_param_with_default : SpecG toks src .lambda_param_with_default parser.lambda.parse_lambda_param_with_default b
  lambda_param_maybe_default : SpecG toks src .lambda_param_maybe_default parser.lambda.parse_lambda_param_maybe_default b
  lambda_param : RuleSpec toks src .lambda_param parser.lambda.parse_lambda_param b
  star_targets : RuleSpec toks src .star_targets parser.target.parse_star_targets b
  star_targets_list_seq : ListSpec toks src .star_targets_list_seq parser.target.parse_star_targets_list_seq b
  star_targets_tuple_seq : ListSpec toks src .star_targets_tuple_seq parser.target.parse_star_targets_tuple_seq b
  star_target : RuleSpec toks src .star_target parser.target.parse_star_target b
  target_with_star_atom : RuleSpec toks src .target_with_star_atom parser.target.parse_target_with_star_atom b
  star_atom : RuleSpec toks src .star_atom parser.target.parse_star_atom b
  t_lookahead : LookaheadSpec toks src b
  t_primary : RuleSpec toks src .t_primary parser.target.parse_t_primary b
  single_subscript_attribute_target : RuleSpec toks src .single_subscript_attribute_target parser.target.parse_single_subscript_attribute_target b
  single_target : RuleSpec toks src .single_target parser.target.parse_single_target b
  del_t_atom : RuleSpec toks src .del_t_atom parser.target.parse_del_t_atom b
  del_target : RuleSpec toks src .del_target parser.target.parse_del_target b
  del_targets : ListSpec toks src .del_targets parser.target.parse_del_targets b
  assignment : RuleSpec toks src .assignment parser.statement.parse_assignment b
  return_stmt : RuleSpec toks src .return_stmt parser.statement.parse_return_stmt b
  break_stmt : RuleSpec toks src .break_stmt parser.statement.parse_break_stmt b
  continue_stmt : RuleSpec toks src .continue_stmt parser.statement.parse_continue_stmt b
  augassign : AugassignSpec toks src b
  global_stmt : RuleSpec toks src .global_stmt parser.statement.parse_global_stmt b
  nonlocal_stmt : RuleSpec toks src .nonlocal_stmt parser.statement.parse_nonlocal_stmt b
  del_stmt : RuleSpec toks src .del_stmt parser.statement.parse_del_stmt b
  yield_stmt : RuleSpec toks src .yield_stmt parser.statement.parse_yield_stmt b
  assert_stmt : RuleSpec toks src .assert_stmt parser.statement.parse_assert_stmt b
  type_alias : RuleSpec toks src .type_alias parser.statement.parse_type_alias b
  import_stmt : RuleSpec toks src .import_stmt parser.statement.parse_import_stmt b
  import_name : RuleSpec toks src .import_name parser.import.parse_import_name b
  import_from : RuleSpec toks src .import_from parser.import.parse_import_from b
  import_from_targets : ListSpec toks src .import_from_targets parser.import.parse_import_from_targets b
  import_from_as_names : ListSpec toks src .import_from_as_names parser.import.parse_import_from_as_names b
  import_from_as_name : RuleSpec toks src .import_from_as_name parser.import.parse_import_from_as_name b
  dotted_as_names : ListSpec toks src .dotted_as_names parser.import.parse_dotted_as_names b
  dotted_as_name : RuleSpec toks src .dotted_as_name parser.import.parse_dotted_as_name b
  dotted_name : RuleSpec toks src .dotted_name parser.import.parse_dotted_name b
  block : ListSpec toks src .block parser.compound.parse_block b
  decorators : ListSpec toks src .decorators parser.compound.parse_decorators b
  if_stmt : StmtSpec toks src .if_stmt parser.compound.parse_if_stmt b
  elif_stmt : StmtSpec toks src .elif_stmt parser.compound.parse_elif_stmt b
  else_block : ListSpec toks src .else_block parser.compound.parse_else_block b
  while_stmt : StmtSpec toks src .while_stmt parser.compound.parse_while_stmt b
  compound_stmt : StmtSpec toks src .compound_stmt parser.statement.parse_compound_stmt b
  with_item : RuleSpec toks src .with_item parser.compound.parse_with_item b
  finally_block : ListSpec toks src .finally_block parser.compound.parse_finally_block b
  except_block : StmtSpec toks src .except_block parser.compound.parse_except_block b
  except_star_block : StmtSpec toks src .except_star_block parser.compound.parse_except_star_block b
  for_stmt : StmtSpec toks src .for_stmt parser.compound.parse_for_stmt b
  with_stmt : StmtSpec toks src .with_stmt parser.compound.parse_with_stmt b
  try_stmt : StmtSpec toks src .try_stmt parser.compound.parse_try_stmt b
  params : RuleSpec toks src .params parser.parameter.parse_params b
  parameters : RuleSpec toks src .parameters parser.parameter.parse_parameters b
  slash_no_default : ListSpec toks src .slash_no_default parser.parameter.parse_slash_no_default b
  slash_with_default : SpecG toks src .slash_with_default parser.parameter.parse_slash_with_default b
  star_etc : SpecG toks src .star_etc parser.parameter.parse_star_etc b
  kwds : RuleSpec toks src .kwds parser.parameter.parse_kwds b
  param_no_default : RuleSpec toks src .param_no_default parser.parameter.parse_param_no_default b
  param_no_default_star_annotation : RuleSpec toks src .param_no_default_star_annotation parser.parameter.parse_param_no_default_star_annotation b
  param_with_default : SpecG toks src .param_with_default parser.parameter.parse_param_with_default b
  param_maybe_default : SpecG toks src .param_maybe_default parser.parameter.parse_param_maybe_default b
  param : RuleSpec toks src .param parser.parameter.parse_param b
  param_star_annotation : RuleSpec toks src .param_star_annotation parser.parameter.parse_param_star_annotation b
  annotation : RuleSpec toks src .annotation parser.parameter.parse_annotation b
  star_annotation : RuleSpec toks src .star_annotation parser.parameter.parse_star_annotation b
  function_def : StmtSpec toks src .function_def parser.definition.parse_function_def b
  function_def_raw : StmtSpec toks src .function_def_raw parser.definition.parse_function_def_raw b
  class_def : StmtSpec toks src .class_def parser.definition.parse_class_def b
  class_def_raw : StmtSpec toks src .class_def_raw parser.definition.parse_class_def_raw b
  func_type_comment : RuleSpec toks src .func_type_comment parser.definition.parse_func_type_comment b
  type_params : ListSpec toks src .type_params parser.type_param.parse_type_params b
  type_param_seq : ListSpec toks src .type_param_seq parser.type_param.parse_type_param_seq b
  type_param : RuleSpec toks src .type_param parser.type_param.parse_type_param b
  type_param_bound : RuleSpec toks src .type_param_bound parser.type_param.parse_type_param_bound b
  type_param_default : RuleSpec toks src .type_param_default parser.type_param.parse_type_param_default b
  type_param_starred_default : RuleSpec toks src .type_param_starred_default parser.type_param.parse_type_param_starred_default b
  real_number : RuleSpec toks src .real_number parser.pattern.parse_real_number b
  imaginary_number : RuleSpec toks src .imaginary_number parser.pattern.parse_imaginary_number b
  signed_number : RuleSpec toks src .signed_number parser.pattern.parse_signed_number b
  signed_real_number : RuleSpec toks src .signed_real_number parser.pattern.parse_signed_real_number b
  complex_number : RuleSpec toks src .complex_number parser.pattern.parse_complex_number b
  literal_pattern : RuleSpec toks src .literal_pattern parser.pattern.parse_literal_pattern b
  literal_expr : RuleSpec toks src .literal_expr parser.pattern.parse_literal_expr b
  guard : RuleSpec toks src .guard parser.pattern.parse_guard b
  subject_expr : RuleSpec toks src .subject_expr parser.pattern.parse_subject_expr b
  closed_pattern : RuleSpec toks src .closed_pattern parser.pattern.parse_closed_pattern b
  pattern : RuleSpec toks src .pattern parser.pattern.parse_pattern b
  as_pattern : RuleSpec toks src .as_pattern parser.pattern.parse_as_pattern b
  or_pattern : RuleSpec toks src .or_pattern parser.pattern.parse_or_pattern b
  patterns : RuleSpec toks src .patterns parser.pattern.parse_patterns b
  case_block : StmtSpec toks src .case_block parser.pattern.parse_case_block b
  match_stmt : StmtSpec toks src .match_stmt parser.pattern.parse_match_stmt b
  attr : RuleSpec toks src .attr parser.pattern.parse_attr b
  name_or_attr : RuleSpec toks src .name_or_attr parser.pattern.parse_name_or_attr b
  pattern_capture_target : RuleSpec toks src .pattern_capture_target parser.pattern.parse_pattern_capture_target b
  wildcard_pattern : RuleSpec toks src .wildcard_pattern parser.pattern.parse_wildcard_pattern b
  capture_pattern : RuleSpec toks src .capture_pattern parser.pattern.parse_capture_pattern b
  value_pattern : RuleSpec toks src .value_pattern parser.pattern.parse_value_pattern b
  group_pattern : RuleSpec toks src .group_pattern parser.pattern.parse_group_pattern b
  star_pattern : RuleSpec toks src .star_pattern parser.pattern.parse_star_pattern b
  maybe_star_pattern : RuleSpec toks src .maybe_star_pattern parser.pattern.parse_maybe_star_pattern b
  maybe_sequence_pattern : ListSpec toks src .maybe_sequence_pattern parser.pattern.parse_maybe_sequence_pattern b
  open_sequence_pattern : ListSpec toks src .open_sequence_pattern parser.pattern.parse_open_sequence_pattern b
  sequence_pattern : RuleSpec toks src .sequence_pattern parser.pattern.parse_sequence_pattern b
  mapping_pattern : RuleSpec toks src .mapping_pattern parser.pattern.parse_mapping_pattern b
  items_pattern : SpecG toks src .items_pattern parser.pattern.parse_items_pattern b
  key_value_pattern : SpecG toks src .key_value_pattern parser.pattern.parse_key_value_pattern b
  double_star_pattern : RuleSpec toks src .double_star_pattern parser.pattern.parse_double_star_pattern b
  class_pattern : RuleSpec toks src .class_pattern parser.pattern.parse_class_pattern b
  positional_patterns : ListSpec toks src .positional_patterns parser.pattern.parse_positional_patterns b
  keyword_patterns : SpecG toks src .keyword_patterns parser.pattern.parse_keyword_patterns b
  keyword_pattern : SpecG toks src .keyword_pattern parser.pattern.parse_keyword_pattern b

theorem allSpec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks) : ∀ b : Usize, AllSpec toks src b := by
  have key : ∀ n, ∀ b : Usize, b.val = n → AllSpec toks src b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih0 =>
      intro b hb
      have ih : ∀ c : Usize, c.val < b.val → AllSpec toks src c :=
        fun c h => ih0 c.val (by rw [← hb]; exact h) c rfl
      exact ⟨
        parse_file_step toks src b hr (fun c h => (ih c (by scalar_tac)).statements),
        parse_statements_step toks src b hr (fun c h => (ih c (by scalar_tac)).statement),
        parse_statement_step toks src b hr (fun c h => (ih c (by scalar_tac)).compound_stmt) (fun c h => (ih c (by scalar_tac)).simple_stmts),
        parse_simple_stmts_step toks src b hr (fun c h => (ih c (by scalar_tac)).simple_stmt),
        parse_simple_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).assignment) (fun c h => (ih c (by scalar_tac)).type_alias) (fun c h => (ih c (by scalar_tac)).star_expressions) (fun c h => (ih c (by scalar_tac)).return_stmt) (fun c h => (ih c (by scalar_tac)).import_stmt) (fun c h => (ih c (by scalar_tac)).raise_stmt) (fun c h => (ih c (by scalar_tac)).pass_stmt) (fun c h => (ih c (by scalar_tac)).del_stmt) (fun c h => (ih c (by scalar_tac)).yield_stmt) (fun c h => (ih c (by scalar_tac)).assert_stmt) (fun c h => (ih c (by scalar_tac)).break_stmt) (fun c h => (ih c (by scalar_tac)).continue_stmt) (fun c h => (ih c (by scalar_tac)).global_stmt) (fun c h => (ih c (by scalar_tac)).nonlocal_stmt),
        parse_raise_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_pass_stmt_rule_step toks src b hr,
        parse_star_expressions_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_expression),
        parse_star_expression_step toks src b hr (fun c h => (ih c (by scalar_tac)).bitwise_or) (fun c h => (ih c (by scalar_tac)).expression),
        parse_expression_step toks src b hr
          (fun c h => (ih c (by scalar_tac)).expression)
          (fun c h => (ih c (by scalar_tac)).disjunction)
          (fun c h => by
            rw [conditional_body_eq]
            exact desc_rule_step toks src .disjunction expression.disjunction_raw c
              (fun d hd => disjunction_raw_step toks src hr d (ih d (by scalar_tac)).conjunction))
          (fun c h => (ih c (by scalar_tac)).lambdef)
          (fun c h => (ih c (by scalar_tac)).primary),
        parse_disjunction_step toks src b hr (fun c h => (ih c (by scalar_tac)).conjunction),
        parse_conjunction_step toks src b hr (fun c h => (ih c (by scalar_tac)).inversion),
        parse_inversion_step toks src b hr (fun c h => (ih c (by scalar_tac)).inversion) (fun c h => (ih c (by scalar_tac)).comparison),
        parse_comparison_step toks src b hr (fun c h => (ih c (by scalar_tac)).bitwise_or) (fun c h => (ih c (by scalar_tac)).compare_op_bitwise_or_pair),
        parse_bitwise_or_step toks src b hr (fun c h => (ih c (by scalar_tac)).bitwise_xor),
        parse_bitwise_xor_step toks src b hr (fun c h => (ih c (by scalar_tac)).bitwise_and),
        parse_bitwise_and_step toks src b hr (fun c h => (ih c (by scalar_tac)).shift_expr),
        parse_shift_expr_step toks src b hr (fun c h => (ih c (by scalar_tac)).sum),
        parse_sum_step toks src b hr (fun c h => (ih c (by scalar_tac)).term),
        parse_term_step toks src b hr (fun c h => (ih c (by scalar_tac)).factor),
        parse_factor_step toks src b hr (fun c h => (ih c (by scalar_tac)).factor) (fun c h => (ih c (by scalar_tac)).power),
        parse_power_step toks src b hr (fun c h => (ih c (by scalar_tac)).await_primary) (fun c h => (ih c (by scalar_tac)).factor),
        parse_await_primary_step toks src b hr (fun c h => (ih c (by scalar_tac)).primary),
        parse_primary_step toks src b hr (fun c h => (ih c (by scalar_tac)).atom) (fun c h => (ih c (by scalar_tac)).genexp) (fun c h => (ih c (by scalar_tac)).arguments) (fun c h => (ih c (by scalar_tac)).slices),
        parse_atom_step toks src b hr (fun c h => (ih c (by scalar_tac)).strings) (fun c h => (ih c (by scalar_tac)).tuple) (fun c h => (ih c (by scalar_tac)).group) (fun c h => (ih c (by scalar_tac)).genexp) (fun c h => (ih c (by scalar_tac)).list) (fun c h => (ih c (by scalar_tac)).listcomp) (fun c h => (ih c (by scalar_tac)).dict) (fun c h => (ih c (by scalar_tac)).set) (fun c h => (ih c (by scalar_tac)).dictcomp) (fun c h => (ih c (by scalar_tac)).setcomp),
        parse_group_step toks src b (fun c h => (ih c (by scalar_tac)).yield_expr) (fun c h => (ih c (by scalar_tac)).named_expression),
        parse_named_expression_step toks src b (fun c h => (ih c (by scalar_tac)).assignment_expression) (fun c h => (ih c (by scalar_tac)).expression),
        parse_assignment_expression_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_compare_op_bitwise_or_pair_step toks src b (fun c h => (ih c (by scalar_tac)).eq_bitwise_or) (fun c h => (ih c (by scalar_tac)).noteq_bitwise_or) (fun c h => (ih c (by scalar_tac)).lte_bitwise_or) (fun c h => (ih c (by scalar_tac)).lt_bitwise_or) (fun c h => (ih c (by scalar_tac)).gte_bitwise_or) (fun c h => (ih c (by scalar_tac)).gt_bitwise_or) (fun c h => (ih c (by scalar_tac)).notin_bitwise_or) (fun c h => (ih c (by scalar_tac)).in_bitwise_or) (fun c h => (ih c (by scalar_tac)).isnot_bitwise_or) (fun c h => (ih c (by scalar_tac)).is_bitwise_or),
        parse_eq_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_noteq_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_lte_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_lt_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_gte_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_gt_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_notin_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_in_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_isnot_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_is_bitwise_or_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or),
        parse_yield_expr_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).star_expressions),
        parse_expressions_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_star_named_expression_step toks src b hr (fun c h => (ih c (by scalar_tac)).bitwise_or) (fun c h => (ih c (by scalar_tac)).named_expression),
        parse_star_named_expressions_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_named_expression),
        parse_tuple_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_named_expression) (fun c h => (ih c (by scalar_tac)).star_named_expressions),
        parse_list_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_named_expressions),
        parse_set_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_named_expressions),
        parse_slices_step toks src b hr (fun c h => (ih c (by scalar_tac)).slice) (fun c h => (ih c (by scalar_tac)).starred_expression),
        parse_slice_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).named_expression),
        parse_dict_step toks src b hr (fun c h => (ih c (by scalar_tac)).double_starred_kvpairs),
        parse_double_starred_kvpairs_step toks src b hr (fun c h => (ih c (by scalar_tac)).double_starred_kvpair),
        parse_double_starred_kvpair_step toks src b (fun c h => (ih c (by scalar_tac)).bitwise_or) (fun c h => (ih c (by scalar_tac)).kvpair),
        parse_kvpair_step toks src b (fun c h => (ih c (by scalar_tac)).expression),
        parse_genexp_step toks src b hr (fun c h => (ih c (by scalar_tac)).assignment_expression) (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).for_if_clauses),
        parse_listcomp_step toks src b hr (fun c h => (ih c (by scalar_tac)).named_expression) (fun c h => (ih c (by scalar_tac)).for_if_clauses),
        parse_setcomp_step toks src b hr (fun c h => (ih c (by scalar_tac)).named_expression) (fun c h => (ih c (by scalar_tac)).for_if_clauses),
        parse_dictcomp_step toks src b hr (fun c h => (ih c (by scalar_tac)).kvpair) (fun c h => (ih c (by scalar_tac)).for_if_clauses),
        parse_for_if_clauses_step toks src b hr (fun c h => (ih c (by scalar_tac)).for_if_clause),
        parse_for_if_clause_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_targets) (fun c h => (ih c (by scalar_tac)).disjunction),
        parse_starred_expression_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_kwarg_or_starred_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).starred_expression),
        parse_kwarg_or_double_starred_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_kwargs_step toks src b hr (fun c h => (ih c (by scalar_tac)).kwarg_or_starred) (fun c h => (ih c (by scalar_tac)).kwarg_or_double_starred),
        parse_args_step toks src b hr (fun c h => (ih c (by scalar_tac)).starred_expression) (fun c h => (ih c (by scalar_tac)).assignment_expression) (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).kwargs),
        argsSpec_of_specG toks src _ _ b (parse_arguments_step toks src b (fun c h => (ih c (by scalar_tac)).args)),
        parse_annotated_rhs_step toks src b (fun c h => (ih c (by scalar_tac)).yield_expr) (fun c h => (ih c (by scalar_tac)).star_expressions),
        parse_fstring_conversion_step toks src b hr,
        parse_string_step toks src b hr,
        parse_fstring_format_spec_step toks src b hr (fun c h => (ih c (by scalar_tac)).fstring_replacement_field),
        parse_fstring_middle_step toks src b hr (fun c h => (ih c (by scalar_tac)).fstring_replacement_field),
        parse_fstring_replacement_field_step toks src b hr (fun c h => (ih c (by scalar_tac)).annotated_rhs) (fun c h => (ih c (by scalar_tac)).fstring_conversion) (fun c h => (ih c (by scalar_tac)).fstring_full_format_spec),
        parse_fstring_full_format_spec_step hr.1 toks src b hr (fun c h => (ih c (by scalar_tac)).fstring_format_spec),
        parse_fstring_step hr.1 toks src b hr (fun c h => (ih c (by scalar_tac)).fstring_middle),
        parse_strings_step hr.1 toks src b hr (fun c h => (ih c (by scalar_tac)).fstring) (fun c h => (ih c (by scalar_tac)).string) (fun c h => (ih c (by scalar_tac)).tstring),
        parse_tstring_step hr.1 toks src b hr (fun c h => (ih c (by scalar_tac)).tstring_middle),
        parse_tstring_middle_step toks src b hr (fun c h => (ih c (by scalar_tac)).tstring_replacement_field),
        parse_tstring_replacement_field_step toks src b hr (fun c h => (ih c (by scalar_tac)).annotated_rhs) (fun c h => (ih c (by scalar_tac)).fstring_conversion) (fun c h => (ih c (by scalar_tac)).tstring_full_format_spec),
        parse_tstring_full_format_spec_step hr.1 toks src b hr (fun c h => (ih c (by scalar_tac)).tstring_format_spec),
        parse_tstring_format_spec_step toks src b hr (fun c h => (ih c (by scalar_tac)).tstring_format_spec_replacement_field),
        parse_tstring_format_spec_replacement_field_step toks src b hr (fun c h => (ih c (by scalar_tac)).annotated_rhs) (fun c h => (ih c (by scalar_tac)).fstring_conversion) (fun c h => (ih c (by scalar_tac)).tstring_full_format_spec),
        parse_lambdef_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_params) (fun c h => (ih c (by scalar_tac)).expression),
        parse_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_lambda_params_step toks src b (fun c h => (ih c (by scalar_tac)).lambda_parameters),
        parse_lambda_parameters_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_slash_no_default) (fun c h => (ih c (by scalar_tac)).lambda_param_no_default) (fun c h => (ih c (by scalar_tac)).lambda_param_with_default) (fun c h => (ih c (by scalar_tac)).lambda_slash_with_default) (fun c h => (ih c (by scalar_tac)).lambda_star_etc),
        parse_lambda_slash_no_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param_no_default),
        parse_lambda_slash_with_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param_no_default) (fun c h => (ih c (by scalar_tac)).lambda_param_with_default),
        parse_lambda_star_etc_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param_no_default) (fun c h => (ih c (by scalar_tac)).lambda_param_maybe_default) (fun c h => (ih c (by scalar_tac)).lambda_kwds),
        parse_lambda_kwds_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param_no_default),
        parse_lambda_param_no_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param),
        parse_lambda_param_with_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param) (fun c h => (ih c (by scalar_tac)).default),
        parse_lambda_param_maybe_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).lambda_param) (fun c h => (ih c (by scalar_tac)).default),
        parse_lambda_param_step toks src b hr,
        parse_star_targets_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_target),
        parse_star_targets_list_seq_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_target),
        parse_star_targets_tuple_seq_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_target),
        parse_star_target_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_target) (fun c h => (ih c (by scalar_tac)).target_with_star_atom),
        parse_target_with_star_atom_step toks src b hr (fun c h => (ih c (by scalar_tac)).t_primary) (fun c h => (ih c (by scalar_tac)).t_lookahead) (fun c h => (ih c (by scalar_tac)).slices) (fun c h => (ih c (by scalar_tac)).star_atom),
        parse_star_atom_step toks src b hr (fun c h => (ih c (by scalar_tac)).target_with_star_atom) (fun c h => (ih c (by scalar_tac)).star_targets_tuple_seq) (fun c h => (ih c (by scalar_tac)).star_targets_list_seq),
        parse_t_lookahead_step toks src b,
        parse_t_primary_step toks src b hr (fun c h => (ih c (by scalar_tac)).atom) (fun c h => (ih c (by scalar_tac)).genexp) (fun c h => (ih c (by scalar_tac)).arguments) (fun c h => (ih c (by scalar_tac)).slices) (fun c h => (ih c (by scalar_tac)).t_lookahead),
        parse_single_subscript_attribute_target_step toks src b hr (fun c h => (ih c (by scalar_tac)).t_primary) (fun c h => (ih c (by scalar_tac)).t_lookahead) (fun c h => (ih c (by scalar_tac)).slices),
        parse_single_target_step toks src b hr (fun c h => (ih c (by scalar_tac)).single_subscript_attribute_target) (fun c h => (ih c (by scalar_tac)).single_target),
        parse_del_t_atom_step toks src b hr (fun c h => (ih c (by scalar_tac)).del_target) (fun c h => (ih c (by scalar_tac)).del_targets),
        parse_del_target_step toks src b hr (fun c h => (ih c (by scalar_tac)).t_primary) (fun c h => (ih c (by scalar_tac)).t_lookahead) (fun c h => (ih c (by scalar_tac)).slices) (fun c h => (ih c (by scalar_tac)).del_t_atom),
        parse_del_targets_step toks src b hr (fun c h => (ih c (by scalar_tac)).del_target),
        parse_assignment_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).annotated_rhs) (fun c h => (ih c (by scalar_tac)).star_targets) (fun c h => (ih c (by scalar_tac)).single_target) (fun c h => (ih c (by scalar_tac)).single_subscript_attribute_target) (fun c h => (ih c (by scalar_tac)).augassign),
        parse_return_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_expressions),
        parse_break_stmt_step toks src b hr,
        parse_continue_stmt_step toks src b hr,
        parse_augassign_step toks src b,
        parse_global_stmt_step toks src b hr,
        parse_nonlocal_stmt_step toks src b hr,
        parse_del_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).del_targets) (fun c h => del_targets_solid_step toks src c hr (fun c' h' => (ih c' (by scalar_tac)).del_target)),
        parse_yield_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).yield_expr),
        parse_assert_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_type_alias_step toks src b hr (fun c h => (ih c (by scalar_tac)).type_params) (fun c h => (ih c (by scalar_tac)).expression),
        parse_import_stmt_step toks src b (fun c h => (ih c (by scalar_tac)).import_name) (fun c h => (ih c (by scalar_tac)).import_from),
        parse_import_name_step toks src b hr (fun c h => (ih c (by scalar_tac)).dotted_as_names) (fun c h => dotted_as_names_solid_step toks src c hr (fun c' h' => (ih c' (by scalar_tac)).dotted_as_name)),
        parse_import_from_step toks src b hr (fun c h => (ih c (by scalar_tac)).dotted_name) (fun c h => (ih c (by scalar_tac)).import_from_targets) (fun c h => targets_solid_step toks src c hr (fun c' h' => (ih c' (by scalar_tac)).import_from_as_names) (fun c' h' => import_from_as_names_solid_step toks src c' hr (fun c'' h'' => (ih c'' (by scalar_tac)).import_from_as_name))),
        parse_import_from_targets_step toks src b hr (fun c h => (ih c (by scalar_tac)).import_from_as_names),
        parse_import_from_as_names_step toks src b hr (fun c h => (ih c (by scalar_tac)).import_from_as_name),
        parse_import_from_as_name_step toks src b hr,
        parse_dotted_as_names_step toks src b hr (fun c h => (ih c (by scalar_tac)).dotted_as_name),
        parse_dotted_as_name_step toks src b hr (fun c h => (ih c (by scalar_tac)).dotted_name),
        parse_dotted_name_step toks src b hr,
        parse_block_step toks src b (fun c h => (ih c (by scalar_tac)).statements) (fun c h => (ih c (by scalar_tac)).simple_stmts),
        parse_decorators_step toks src b hr (fun c h => (ih c (by scalar_tac)).named_expression),
        parse_if_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).named_expression) (fun c h => (ih c (by scalar_tac)).block) (fun c h => (ih c (by scalar_tac)).else_block) (fun c h => (ih c (by scalar_tac)).elif_stmt),
        parse_elif_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).named_expression) (fun c h => (ih c (by scalar_tac)).block) (fun c h => (ih c (by scalar_tac)).else_block) (fun c h => (ih c (by scalar_tac)).elif_stmt),
        parse_else_block_step toks src b (fun c h => (ih c (by scalar_tac)).block),
        parse_while_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).named_expression) (fun c h => (ih c (by scalar_tac)).block) (fun c h => (ih c (by scalar_tac)).else_block),
        parse_compound_stmt_step toks src b (fun c h => (ih c (by scalar_tac)).function_def) (fun c h => (ih c (by scalar_tac)).if_stmt) (fun c h => (ih c (by scalar_tac)).class_def) (fun c h => (ih c (by scalar_tac)).with_stmt) (fun c h => (ih c (by scalar_tac)).for_stmt) (fun c h => (ih c (by scalar_tac)).try_stmt) (fun c h => (ih c (by scalar_tac)).while_stmt) (fun c h => (ih c (by scalar_tac)).match_stmt),
        parse_with_item_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).star_target),
        parse_finally_block_step toks src b (fun c h => (ih c (by scalar_tac)).block),
        parse_except_block_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).expressions) (fun c h => (ih c (by scalar_tac)).block),
        parse_except_star_block_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).expressions) (fun c h => (ih c (by scalar_tac)).block),
        parse_for_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_targets) (fun c h => (ih c (by scalar_tac)).star_expressions) (fun c h => (ih c (by scalar_tac)).block) (fun c h => (ih c (by scalar_tac)).else_block),
        parse_with_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).with_item) (fun c h => (ih c (by scalar_tac)).block),
        parse_try_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).block) (fun c h => (ih c (by scalar_tac)).else_block) (fun c h => (ih c (by scalar_tac)).finally_block) (fun c h => (ih c (by scalar_tac)).except_block) (fun c h => (ih c (by scalar_tac)).except_star_block),
        parse_params_step toks src b (fun c h => (ih c (by scalar_tac)).parameters),
        parse_parameters_step toks src b hr (fun c h => (ih c (by scalar_tac)).slash_no_default) (fun c h => (ih c (by scalar_tac)).param_no_default) (fun c h => (ih c (by scalar_tac)).param_with_default) (fun c h => (ih c (by scalar_tac)).slash_with_default) (fun c h => (ih c (by scalar_tac)).star_etc),
        parse_slash_no_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).param_no_default),
        parse_slash_with_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).param_no_default) (fun c h => (ih c (by scalar_tac)).param_with_default),
        parse_star_etc_step toks src b hr (fun c h => (ih c (by scalar_tac)).param_no_default) (fun c h => (ih c (by scalar_tac)).param_no_default_star_annotation) (fun c h => (ih c (by scalar_tac)).param_maybe_default) (fun c h => (ih c (by scalar_tac)).kwds),
        parse_kwds_step toks src b hr (fun c h => (ih c (by scalar_tac)).param_no_default),
        parse_param_no_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).param),
        parse_param_no_default_star_annotation_step toks src b hr (fun c h => (ih c (by scalar_tac)).param_star_annotation),
        parse_param_with_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).param) (fun c h => (ih c (by scalar_tac)).default),
        parse_param_maybe_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).param) (fun c h => (ih c (by scalar_tac)).default),
        parse_param_step toks src b hr (fun c h => (ih c (by scalar_tac)).annotation),
        parse_param_star_annotation_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_annotation),
        parse_annotation_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_star_annotation_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_expression),
        parse_function_def_step toks src b hr (fun c h => (ih c (by scalar_tac)).decorators) (fun c h => (ih c (by scalar_tac)).function_def_raw) (fun c h => (ih c (by scalar_tac)).type_params) (fun c h => (ih c (by scalar_tac)).params) (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).func_type_comment) (fun c h => (ih c (by scalar_tac)).block),
        parse_function_def_raw_step toks src b hr (fun c h => (ih c (by scalar_tac)).type_params) (fun c h => (ih c (by scalar_tac)).params) (fun c h => (ih c (by scalar_tac)).expression) (fun c h => (ih c (by scalar_tac)).func_type_comment) (fun c h => (ih c (by scalar_tac)).block),
        parse_class_def_step toks src b hr (fun c h => (ih c (by scalar_tac)).decorators) (fun c h => (ih c (by scalar_tac)).class_def_raw) (fun c h => (ih c (by scalar_tac)).type_params) (fun c h => (ih c (by scalar_tac)).arguments) (fun c h => (ih c (by scalar_tac)).block),
        parse_class_def_raw_step toks src b hr (fun c h => (ih c (by scalar_tac)).type_params) (fun c h => (ih c (by scalar_tac)).arguments) (fun c h => (ih c (by scalar_tac)).block),
        parse_func_type_comment_step toks src b,
        parse_type_params_step toks src b hr (fun c h => (ih c (by scalar_tac)).type_param_seq),
        parse_type_param_seq_step toks src b hr (fun c h => (ih c (by scalar_tac)).type_param),
        parse_type_param_step toks src b hr (fun c h => (ih c (by scalar_tac)).type_param_bound) (fun c h => (ih c (by scalar_tac)).type_param_default) (fun c h => (ih c (by scalar_tac)).type_param_starred_default),
        parse_type_param_bound_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_type_param_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).expression),
        parse_type_param_starred_default_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_expression),
        parse_real_number_step toks src b hr,
        parse_imaginary_number_step toks src b hr,
        parse_signed_number_step toks src b hr,
        parse_signed_real_number_step toks src b hr (fun c h => (ih c (by scalar_tac)).real_number),
        parse_complex_number_step toks src b hr (fun c h => (ih c (by scalar_tac)).signed_real_number) (fun c h => (ih c (by scalar_tac)).imaginary_number),
        parse_literal_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).signed_number) (fun c h => (ih c (by scalar_tac)).complex_number) (fun c h => (ih c (by scalar_tac)).strings),
        parse_literal_expr_step toks src b hr (fun c h => (ih c (by scalar_tac)).signed_number) (fun c h => (ih c (by scalar_tac)).complex_number) (fun c h => (ih c (by scalar_tac)).strings),
        parse_guard_step toks src b (fun c h => (ih c (by scalar_tac)).named_expression),
        parse_subject_expr_step toks src b hr (fun c h => (ih c (by scalar_tac)).star_named_expression) (fun c h => (ih c (by scalar_tac)).star_named_expressions) (fun c h => star_named_solid_step toks src c hr (fun c' h' => (ih c' (by scalar_tac)).star_named_expression)) (fun c h => (ih c (by scalar_tac)).named_expression),
        parse_closed_pattern_step toks src b (fun c h => (ih c (by scalar_tac)).literal_pattern) (fun c h => (ih c (by scalar_tac)).capture_pattern) (fun c h => (ih c (by scalar_tac)).wildcard_pattern) (fun c h => (ih c (by scalar_tac)).value_pattern) (fun c h => (ih c (by scalar_tac)).group_pattern) (fun c h => (ih c (by scalar_tac)).sequence_pattern) (fun c h => (ih c (by scalar_tac)).mapping_pattern) (fun c h => (ih c (by scalar_tac)).class_pattern),
        parse_pattern_step toks src b (fun c h => (ih c (by scalar_tac)).as_pattern) (fun c h => (ih c (by scalar_tac)).or_pattern),
        parse_as_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).or_pattern) (fun c h => (ih c (by scalar_tac)).pattern_capture_target),
        parse_or_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).closed_pattern),
        parse_patterns_step toks src b hr (fun c h => (ih c (by scalar_tac)).open_sequence_pattern) (fun c h => open_seq_solid_step toks src c hr (fun c' h' => (ih c' (by scalar_tac)).maybe_star_pattern) (fun c' h' => (ih c' (by scalar_tac)).maybe_sequence_pattern) (fun c' h' => maybe_seq_solid_step toks src c' hr (fun c'' h'' => (ih c'' (by scalar_tac)).maybe_star_pattern))) (fun c h => (ih c (by scalar_tac)).pattern),
        parse_case_block_step toks src b hr (fun c h => (ih c (by scalar_tac)).patterns) (fun c h => (ih c (by scalar_tac)).guard) (fun c h => (ih c (by scalar_tac)).block),
        parse_match_stmt_step toks src b hr (fun c h => (ih c (by scalar_tac)).subject_expr) (fun c h => (ih c (by scalar_tac)).case_block),
        parse_attr_step toks src b hr (fun c _ => seeded_name_or_attr_step toks src hr c),
        parse_name_or_attr_step toks src b hr (fun c h => (ih c (by scalar_tac)).attr),
        parse_pattern_capture_target_step toks src b hr,
        parse_wildcard_pattern_step toks src b hr,
        parse_capture_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).pattern_capture_target),
        parse_value_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).attr),
        parse_group_pattern_step toks src b (fun c h => (ih c (by scalar_tac)).pattern),
        parse_star_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).pattern_capture_target) (fun c h => (ih c (by scalar_tac)).wildcard_pattern),
        parse_maybe_star_pattern_step toks src b (fun c h => (ih c (by scalar_tac)).star_pattern) (fun c h => (ih c (by scalar_tac)).pattern),
        parse_maybe_sequence_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).maybe_star_pattern),
        parse_open_sequence_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).maybe_star_pattern) (fun c h => (ih c (by scalar_tac)).maybe_sequence_pattern) (fun c h => maybe_seq_solid_step toks src c hr (fun c' h' => (ih c' (by scalar_tac)).maybe_star_pattern)),
        parse_sequence_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).maybe_sequence_pattern) (fun c h => (ih c (by scalar_tac)).open_sequence_pattern),
        parse_mapping_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).items_pattern) (fun c h => (ih c (by scalar_tac)).double_star_pattern),
        parse_items_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).key_value_pattern),
        parse_key_value_pattern_step toks src b (fun c h => (ih c (by scalar_tac)).literal_expr) (fun c h => (ih c (by scalar_tac)).attr) (fun c h => (ih c (by scalar_tac)).pattern),
        parse_double_star_pattern_step toks src b (fun c h => (ih c (by scalar_tac)).pattern_capture_target),
        parse_class_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).name_or_attr) (fun c h => (ih c (by scalar_tac)).positional_patterns) (fun c h => (ih c (by scalar_tac)).keyword_patterns),
        parse_positional_patterns_step toks src b hr (fun c h => (ih c (by scalar_tac)).pattern),
        parse_keyword_patterns_step toks src b hr (fun c h => (ih c (by scalar_tac)).keyword_pattern),
        parse_keyword_pattern_step toks src b hr (fun c h => (ih c (by scalar_tac)).pattern)⟩
  exact fun b => key b.val b rfl

theorem parse_file_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, FileSpec toks src parser.statement.parse_file b :=
  fun b => (allSpec toks src hr b).file

theorem parse_statements_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .statements parser.statement.parse_statements b :=
  fun b => (allSpec toks src hr b).statements

theorem parse_statement_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .statement parser.statement.parse_statement b :=
  fun b => (allSpec toks src hr b).statement

theorem parse_simple_stmts_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .simple_stmts parser.statement.parse_simple_stmts b :=
  fun b => (allSpec toks src hr b).simple_stmts

theorem parse_simple_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .simple_stmt parser.statement.parse_simple_stmt b :=
  fun b => (allSpec toks src hr b).simple_stmt

theorem parse_raise_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .raise_stmt parser.statement.parse_raise_stmt b :=
  fun b => (allSpec toks src hr b).raise_stmt

theorem parse_pass_stmt_rule_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .pass_stmt parser.statement.parse_pass_stmt b :=
  fun b => (allSpec toks src hr b).pass_stmt

theorem parse_star_expressions_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_expressions parser.expression.parse_star_expressions b :=
  fun b => (allSpec toks src hr b).star_expressions

theorem parse_star_expression_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_expression parser.expression.parse_star_expression b :=
  fun b => (allSpec toks src hr b).star_expression

theorem parse_expression_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .expression parser.expression.parse_expression b :=
  fun b => (allSpec toks src hr b).expression

theorem parse_disjunction_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .disjunction parser.expression.parse_disjunction b :=
  fun b => (allSpec toks src hr b).disjunction

theorem parse_conjunction_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .conjunction parser.expression.parse_conjunction b :=
  fun b => (allSpec toks src hr b).conjunction

theorem parse_inversion_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .inversion parser.expression.parse_inversion b :=
  fun b => (allSpec toks src hr b).inversion

theorem parse_comparison_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .comparison parser.expression.parse_comparison b :=
  fun b => (allSpec toks src hr b).comparison

theorem parse_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .bitwise_or parser.expression.parse_bitwise_or b :=
  fun b => (allSpec toks src hr b).bitwise_or

theorem parse_bitwise_xor_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .bitwise_xor parser.expression.parse_bitwise_xor b :=
  fun b => (allSpec toks src hr b).bitwise_xor

theorem parse_bitwise_and_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .bitwise_and parser.expression.parse_bitwise_and b :=
  fun b => (allSpec toks src hr b).bitwise_and

theorem parse_shift_expr_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .shift_expr parser.expression.parse_shift_expr b :=
  fun b => (allSpec toks src hr b).shift_expr

theorem parse_sum_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .sum parser.expression.parse_sum b :=
  fun b => (allSpec toks src hr b).sum

theorem parse_term_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .term parser.expression.parse_term b :=
  fun b => (allSpec toks src hr b).term

theorem parse_factor_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .factor parser.expression.parse_factor b :=
  fun b => (allSpec toks src hr b).factor

theorem parse_power_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .power parser.expression.parse_power b :=
  fun b => (allSpec toks src hr b).power

theorem parse_await_primary_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .await_primary parser.expression.parse_await_primary b :=
  fun b => (allSpec toks src hr b).await_primary

theorem parse_primary_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .primary parser.expression.parse_primary b :=
  fun b => (allSpec toks src hr b).primary

theorem parse_atom_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .atom parser.expression.parse_atom b :=
  fun b => (allSpec toks src hr b).atom

theorem parse_group_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .group parser.expression.parse_group b :=
  fun b => (allSpec toks src hr b).group

theorem parse_named_expression_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .named_expression parser.expression.parse_named_expression b :=
  fun b => (allSpec toks src hr b).named_expression

theorem parse_assignment_expression_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .assignment_expression parser.expression.parse_assignment_expression b :=
  fun b => (allSpec toks src hr b).assignment_expression

theorem parse_compare_op_bitwise_or_pair_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .compare_op_bitwise_or_pair parser.expression.parse_compare_op_bitwise_or_pair b :=
  fun b => (allSpec toks src hr b).compare_op_bitwise_or_pair

theorem parse_eq_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .eq_bitwise_or parser.expression.parse_eq_bitwise_or b :=
  fun b => (allSpec toks src hr b).eq_bitwise_or

theorem parse_noteq_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .noteq_bitwise_or parser.expression.parse_noteq_bitwise_or b :=
  fun b => (allSpec toks src hr b).noteq_bitwise_or

theorem parse_lte_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .lte_bitwise_or parser.expression.parse_lte_bitwise_or b :=
  fun b => (allSpec toks src hr b).lte_bitwise_or

theorem parse_lt_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .lt_bitwise_or parser.expression.parse_lt_bitwise_or b :=
  fun b => (allSpec toks src hr b).lt_bitwise_or

theorem parse_gte_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .gte_bitwise_or parser.expression.parse_gte_bitwise_or b :=
  fun b => (allSpec toks src hr b).gte_bitwise_or

theorem parse_gt_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .gt_bitwise_or parser.expression.parse_gt_bitwise_or b :=
  fun b => (allSpec toks src hr b).gt_bitwise_or

theorem parse_notin_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .notin_bitwise_or parser.expression.parse_notin_bitwise_or b :=
  fun b => (allSpec toks src hr b).notin_bitwise_or

theorem parse_in_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .in_bitwise_or parser.expression.parse_in_bitwise_or b :=
  fun b => (allSpec toks src hr b).in_bitwise_or

theorem parse_isnot_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .isnot_bitwise_or parser.expression.parse_isnot_bitwise_or b :=
  fun b => (allSpec toks src hr b).isnot_bitwise_or

theorem parse_is_bitwise_or_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, PairSpec toks src .is_bitwise_or parser.expression.parse_is_bitwise_or b :=
  fun b => (allSpec toks src hr b).is_bitwise_or

theorem parse_yield_expr_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .yield_expr parser.expression.parse_yield_expr b :=
  fun b => (allSpec toks src hr b).yield_expr

theorem parse_expressions_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .expressions parser.expression.parse_expressions b :=
  fun b => (allSpec toks src hr b).expressions

theorem parse_star_named_expression_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_named_expression parser.expression.parse_star_named_expression b :=
  fun b => (allSpec toks src hr b).star_named_expression

theorem parse_star_named_expressions_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .star_named_expressions parser.expression.parse_star_named_expressions b :=
  fun b => (allSpec toks src hr b).star_named_expressions

theorem parse_tuple_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tuple parser.expression.parse_tuple b :=
  fun b => (allSpec toks src hr b).tuple

theorem parse_list_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .list parser.expression.parse_list b :=
  fun b => (allSpec toks src hr b).list

theorem parse_set_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .set parser.expression.parse_set b :=
  fun b => (allSpec toks src hr b).set

theorem parse_slices_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .slices parser.expression.parse_slices b :=
  fun b => (allSpec toks src hr b).slices

theorem parse_slice_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .slice parser.display.parse_slice b :=
  fun b => (allSpec toks src hr b).slice

theorem parse_dict_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .dict parser.expression.parse_dict b :=
  fun b => (allSpec toks src hr b).dict

theorem parse_double_starred_kvpairs_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .double_starred_kvpairs parser.display.parse_double_starred_kvpairs b :=
  fun b => (allSpec toks src hr b).double_starred_kvpairs

theorem parse_double_starred_kvpair_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .double_starred_kvpair parser.display.parse_double_starred_kvpair b :=
  fun b => (allSpec toks src hr b).double_starred_kvpair

theorem parse_kvpair_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .kvpair parser.display.parse_kvpair b :=
  fun b => (allSpec toks src hr b).kvpair

theorem parse_genexp_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .genexp parser.expression.parse_genexp b :=
  fun b => (allSpec toks src hr b).genexp

theorem parse_listcomp_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .listcomp parser.expression.parse_listcomp b :=
  fun b => (allSpec toks src hr b).listcomp

theorem parse_setcomp_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .setcomp parser.expression.parse_setcomp b :=
  fun b => (allSpec toks src hr b).setcomp

theorem parse_dictcomp_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .dictcomp parser.expression.parse_dictcomp b :=
  fun b => (allSpec toks src hr b).dictcomp

theorem parse_for_if_clauses_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .for_if_clauses parser.comprehension.parse_for_if_clauses b :=
  fun b => (allSpec toks src hr b).for_if_clauses

theorem parse_for_if_clause_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .for_if_clause parser.comprehension.parse_for_if_clause b :=
  fun b => (allSpec toks src hr b).for_if_clause

theorem parse_starred_expression_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .starred_expression parser.argument.parse_starred_expression b :=
  fun b => (allSpec toks src hr b).starred_expression

theorem parse_kwarg_or_starred_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .kwarg_or_starred parser.argument.parse_kwarg_or_starred b :=
  fun b => (allSpec toks src hr b).kwarg_or_starred

theorem parse_kwarg_or_double_starred_spec (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) :
    ∀ b, RuleSpec toks src .kwarg_or_double_starred parser.argument.parse_kwarg_or_double_starred b :=
  fun b => (allSpec toks src hr b).kwarg_or_double_starred

theorem parse_kwargs_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .kwargs parser.argument.parse_kwargs b :=
  fun b => (allSpec toks src hr b).kwargs

theorem parse_args_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .args parser.argument.parse_args b :=
  fun b => (allSpec toks src hr b).args

theorem parse_arguments_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ArgsSpec toks src .arguments parser.expression.parse_arguments b :=
  fun b => (allSpec toks src hr b).arguments

theorem parse_annotated_rhs_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .annotated_rhs parser.statement.parse_annotated_rhs b :=
  fun b => (allSpec toks src hr b).annotated_rhs

theorem parse_fstring_conversion_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .fstring_conversion parser.string.parse_fstring_conversion b :=
  fun b => (allSpec toks src hr b).fstring_conversion

theorem parse_string_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .string parser.string.parse_string b :=
  fun b => (allSpec toks src hr b).string

theorem parse_fstring_format_spec_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .fstring_format_spec parser.string.parse_fstring_format_spec b :=
  fun b => (allSpec toks src hr b).fstring_format_spec

theorem parse_fstring_middle_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .fstring_middle parser.string.parse_fstring_middle b :=
  fun b => (allSpec toks src hr b).fstring_middle

theorem parse_fstring_replacement_field_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .fstring_replacement_field parser.string.parse_fstring_replacement_field b :=
  fun b => (allSpec toks src hr b).fstring_replacement_field

theorem parse_fstring_full_format_spec_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .fstring_full_format_spec parser.string.parse_fstring_full_format_spec b :=
  fun b => (allSpec toks src hr b).fstring_full_format_spec

theorem parse_fstring_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .fstring parser.string.parse_fstring b :=
  fun b => (allSpec toks src hr b).fstring

theorem parse_strings_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .strings parser.string.parse_strings b :=
  fun b => (allSpec toks src hr b).strings

theorem parse_tstring_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tstring parser.string.parse_tstring b :=
  fun b => (allSpec toks src hr b).tstring

theorem parse_tstring_middle_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tstring_middle parser.string.parse_tstring_middle b :=
  fun b => (allSpec toks src hr b).tstring_middle

theorem parse_tstring_replacement_field_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tstring_replacement_field parser.string.parse_tstring_replacement_field b :=
  fun b => (allSpec toks src hr b).tstring_replacement_field

theorem parse_tstring_replacement_field_text (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (b : Usize) (seeds : Seeds) (s : Parser) (pos : Usize)
    (he : EndsEof toks) (hfit : SeedsFit .tstring_replacement_field seeds pos.val) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    string.parse_tstring_replacement_field src s pos b ⦃ r s' =>
      ∀ hit, r = .Ok (some hit) → FieldText src toks pos (viewOf s') hit ⦄ := by
  rw [parse_tstring_replacement_field_eq]
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescend_zero tiFieldBody src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩ hit h
    cases h
  · refine viaDescend_pos tiFieldBody src s pos b (by scalar_tac) (fun x _ => ?_)
    have rules := allSpec toks src hr x
    refine WP.spec_mono (ti_field_alt hr.1 toks src seeds pos x 0 (Nat.zero_le _) hfit he hr
      rules.annotated_rhs rules.fstring_conversion rules.tstring_full_format_spec s hg hml hm hms) ?_
    rintro ⟨r, s1⟩ ⟨_, _, _, _, _, ha⟩ hit rfl
    obtain ⟨_, _, _, htext⟩ := ha
    exact htext

theorem parse_tstring_full_format_spec_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tstring_full_format_spec parser.string.parse_tstring_full_format_spec b :=
  fun b => (allSpec toks src hr b).tstring_full_format_spec

theorem parse_tstring_format_spec_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tstring_format_spec parser.string.parse_tstring_format_spec b :=
  fun b => (allSpec toks src hr b).tstring_format_spec

theorem parse_tstring_format_spec_replacement_field_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .tstring_format_spec_replacement_field parser.string.parse_tstring_format_spec_replacement_field b :=
  fun b => (allSpec toks src hr b).tstring_format_spec_replacement_field

theorem parse_lambdef_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .lambdef expression.parse_lambdef b :=
  fun b => (allSpec toks src hr b).lambdef

theorem parse_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .default parameter.parse_default b :=
  fun b => (allSpec toks src hr b).default

theorem parse_lambda_params_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .lambda_params lambda.parse_lambda_params b :=
  fun b => (allSpec toks src hr b).lambda_params

theorem parse_lambda_parameters_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .lambda_parameters lambda.parse_lambda_parameters b :=
  fun b => (allSpec toks src hr b).lambda_parameters

theorem parse_lambda_slash_no_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .lambda_slash_no_default lambda.parse_lambda_slash_no_default b :=
  fun b => (allSpec toks src hr b).lambda_slash_no_default

theorem parse_lambda_slash_with_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .lambda_slash_with_default lambda.parse_lambda_slash_with_default b :=
  fun b => (allSpec toks src hr b).lambda_slash_with_default

theorem parse_lambda_star_etc_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .lambda_star_etc lambda.parse_lambda_star_etc b :=
  fun b => (allSpec toks src hr b).lambda_star_etc

theorem parse_lambda_kwds_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .lambda_kwds lambda.parse_lambda_kwds b :=
  fun b => (allSpec toks src hr b).lambda_kwds

theorem parse_lambda_param_no_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .lambda_param_no_default lambda.parse_lambda_param_no_default b :=
  fun b => (allSpec toks src hr b).lambda_param_no_default

theorem parse_lambda_param_with_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .lambda_param_with_default lambda.parse_lambda_param_with_default b :=
  fun b => (allSpec toks src hr b).lambda_param_with_default

theorem parse_lambda_param_maybe_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .lambda_param_maybe_default lambda.parse_lambda_param_maybe_default b :=
  fun b => (allSpec toks src hr b).lambda_param_maybe_default

theorem parse_lambda_param_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .lambda_param lambda.parse_lambda_param b :=
  fun b => (allSpec toks src hr b).lambda_param


theorem parse_star_targets_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_targets parser.target.parse_star_targets b :=
  fun b => (allSpec toks src hr b).star_targets

theorem parse_star_targets_list_seq_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .star_targets_list_seq parser.target.parse_star_targets_list_seq b :=
  fun b => (allSpec toks src hr b).star_targets_list_seq

theorem parse_star_targets_tuple_seq_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .star_targets_tuple_seq parser.target.parse_star_targets_tuple_seq b :=
  fun b => (allSpec toks src hr b).star_targets_tuple_seq

theorem parse_star_target_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_target parser.target.parse_star_target b :=
  fun b => (allSpec toks src hr b).star_target

theorem parse_target_with_star_atom_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .target_with_star_atom parser.target.parse_target_with_star_atom b :=
  fun b => (allSpec toks src hr b).target_with_star_atom

theorem parse_star_atom_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_atom parser.target.parse_star_atom b :=
  fun b => (allSpec toks src hr b).star_atom

theorem parse_t_lookahead_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, LookaheadSpec toks src b :=
  fun b => (allSpec toks src hr b).t_lookahead

theorem parse_t_primary_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .t_primary parser.target.parse_t_primary b :=
  fun b => (allSpec toks src hr b).t_primary

theorem parse_single_subscript_attribute_target_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .single_subscript_attribute_target parser.target.parse_single_subscript_attribute_target b :=
  fun b => (allSpec toks src hr b).single_subscript_attribute_target

theorem parse_single_target_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .single_target parser.target.parse_single_target b :=
  fun b => (allSpec toks src hr b).single_target

theorem parse_del_t_atom_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .del_t_atom parser.target.parse_del_t_atom b :=
  fun b => (allSpec toks src hr b).del_t_atom

theorem parse_del_target_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .del_target parser.target.parse_del_target b :=
  fun b => (allSpec toks src hr b).del_target

theorem parse_del_targets_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .del_targets parser.target.parse_del_targets b :=
  fun b => (allSpec toks src hr b).del_targets

theorem parse_assignment_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .assignment parser.statement.parse_assignment b :=
  fun b => (allSpec toks src hr b).assignment

theorem parse_return_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .return_stmt parser.statement.parse_return_stmt b :=
  fun b => (allSpec toks src hr b).return_stmt

theorem parse_break_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .break_stmt parser.statement.parse_break_stmt b :=
  fun b => (allSpec toks src hr b).break_stmt

theorem parse_continue_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .continue_stmt parser.statement.parse_continue_stmt b :=
  fun b => (allSpec toks src hr b).continue_stmt

theorem parse_augassign_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, AugassignSpec toks src b :=
  fun b => (allSpec toks src hr b).augassign

theorem parse_global_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .global_stmt parser.statement.parse_global_stmt b :=
  fun b => (allSpec toks src hr b).global_stmt

theorem parse_nonlocal_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .nonlocal_stmt parser.statement.parse_nonlocal_stmt b :=
  fun b => (allSpec toks src hr b).nonlocal_stmt

theorem parse_del_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .del_stmt parser.statement.parse_del_stmt b :=
  fun b => (allSpec toks src hr b).del_stmt

theorem parse_yield_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .yield_stmt parser.statement.parse_yield_stmt b :=
  fun b => (allSpec toks src hr b).yield_stmt

theorem parse_assert_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .assert_stmt parser.statement.parse_assert_stmt b :=
  fun b => (allSpec toks src hr b).assert_stmt

theorem parse_type_alias_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .type_alias parser.statement.parse_type_alias b :=
  fun b => (allSpec toks src hr b).type_alias

theorem parse_import_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .import_stmt parser.statement.parse_import_stmt b :=
  fun b => (allSpec toks src hr b).import_stmt

theorem parse_import_name_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .import_name parser.import.parse_import_name b :=
  fun b => (allSpec toks src hr b).import_name

theorem parse_import_from_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .import_from parser.import.parse_import_from b :=
  fun b => (allSpec toks src hr b).import_from

theorem parse_import_from_targets_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .import_from_targets parser.import.parse_import_from_targets b :=
  fun b => (allSpec toks src hr b).import_from_targets

theorem parse_import_from_as_names_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .import_from_as_names parser.import.parse_import_from_as_names b :=
  fun b => (allSpec toks src hr b).import_from_as_names

theorem parse_import_from_as_name_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .import_from_as_name parser.import.parse_import_from_as_name b :=
  fun b => (allSpec toks src hr b).import_from_as_name

theorem parse_dotted_as_names_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .dotted_as_names parser.import.parse_dotted_as_names b :=
  fun b => (allSpec toks src hr b).dotted_as_names

theorem parse_dotted_as_name_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .dotted_as_name parser.import.parse_dotted_as_name b :=
  fun b => (allSpec toks src hr b).dotted_as_name

theorem parse_dotted_name_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .dotted_name parser.import.parse_dotted_name b :=
  fun b => (allSpec toks src hr b).dotted_name

theorem parse_block_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .block parser.compound.parse_block b :=
  fun b => (allSpec toks src hr b).block

theorem parse_decorators_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .decorators parser.compound.parse_decorators b :=
  fun b => (allSpec toks src hr b).decorators

theorem parse_if_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .if_stmt parser.compound.parse_if_stmt b :=
  fun b => (allSpec toks src hr b).if_stmt

theorem parse_elif_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .elif_stmt parser.compound.parse_elif_stmt b :=
  fun b => (allSpec toks src hr b).elif_stmt

theorem parse_else_block_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .else_block parser.compound.parse_else_block b :=
  fun b => (allSpec toks src hr b).else_block

theorem parse_while_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .while_stmt parser.compound.parse_while_stmt b :=
  fun b => (allSpec toks src hr b).while_stmt

theorem parse_compound_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .compound_stmt parser.statement.parse_compound_stmt b :=
  fun b => (allSpec toks src hr b).compound_stmt

theorem parse_with_item_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .with_item parser.compound.parse_with_item b :=
  fun b => (allSpec toks src hr b).with_item

theorem parse_finally_block_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .finally_block parser.compound.parse_finally_block b :=
  fun b => (allSpec toks src hr b).finally_block

theorem parse_except_block_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .except_block parser.compound.parse_except_block b :=
  fun b => (allSpec toks src hr b).except_block

theorem parse_except_star_block_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .except_star_block parser.compound.parse_except_star_block b :=
  fun b => (allSpec toks src hr b).except_star_block

theorem parse_for_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .for_stmt parser.compound.parse_for_stmt b :=
  fun b => (allSpec toks src hr b).for_stmt

theorem parse_with_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .with_stmt parser.compound.parse_with_stmt b :=
  fun b => (allSpec toks src hr b).with_stmt

theorem parse_try_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .try_stmt parser.compound.parse_try_stmt b :=
  fun b => (allSpec toks src hr b).try_stmt

theorem parse_params_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .params parser.parameter.parse_params b :=
  fun b => (allSpec toks src hr b).params

theorem parse_parameters_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .parameters parser.parameter.parse_parameters b :=
  fun b => (allSpec toks src hr b).parameters

theorem parse_slash_no_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .slash_no_default parser.parameter.parse_slash_no_default b :=
  fun b => (allSpec toks src hr b).slash_no_default

theorem parse_slash_with_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .slash_with_default parser.parameter.parse_slash_with_default b :=
  fun b => (allSpec toks src hr b).slash_with_default

theorem parse_star_etc_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .star_etc parser.parameter.parse_star_etc b :=
  fun b => (allSpec toks src hr b).star_etc

theorem parse_kwds_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .kwds parser.parameter.parse_kwds b :=
  fun b => (allSpec toks src hr b).kwds

theorem parse_param_no_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .param_no_default parser.parameter.parse_param_no_default b :=
  fun b => (allSpec toks src hr b).param_no_default

theorem parse_param_no_default_star_annotation_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .param_no_default_star_annotation parser.parameter.parse_param_no_default_star_annotation b :=
  fun b => (allSpec toks src hr b).param_no_default_star_annotation

theorem parse_param_with_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .param_with_default parser.parameter.parse_param_with_default b :=
  fun b => (allSpec toks src hr b).param_with_default

theorem parse_param_maybe_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .param_maybe_default parser.parameter.parse_param_maybe_default b :=
  fun b => (allSpec toks src hr b).param_maybe_default

theorem parse_param_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .param parser.parameter.parse_param b :=
  fun b => (allSpec toks src hr b).param

theorem parse_param_star_annotation_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .param_star_annotation parser.parameter.parse_param_star_annotation b :=
  fun b => (allSpec toks src hr b).param_star_annotation

theorem parse_annotation_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .annotation parser.parameter.parse_annotation b :=
  fun b => (allSpec toks src hr b).annotation

theorem parse_star_annotation_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_annotation parser.parameter.parse_star_annotation b :=
  fun b => (allSpec toks src hr b).star_annotation

theorem parse_function_def_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .function_def parser.definition.parse_function_def b :=
  fun b => (allSpec toks src hr b).function_def

theorem parse_function_def_raw_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .function_def_raw parser.definition.parse_function_def_raw b :=
  fun b => (allSpec toks src hr b).function_def_raw

theorem parse_class_def_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .class_def parser.definition.parse_class_def b :=
  fun b => (allSpec toks src hr b).class_def

theorem parse_class_def_raw_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .class_def_raw parser.definition.parse_class_def_raw b :=
  fun b => (allSpec toks src hr b).class_def_raw

theorem parse_func_type_comment_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .func_type_comment parser.definition.parse_func_type_comment b :=
  fun b => (allSpec toks src hr b).func_type_comment

theorem parse_type_params_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .type_params parser.type_param.parse_type_params b :=
  fun b => (allSpec toks src hr b).type_params

theorem parse_type_param_seq_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .type_param_seq parser.type_param.parse_type_param_seq b :=
  fun b => (allSpec toks src hr b).type_param_seq

theorem parse_type_param_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .type_param parser.type_param.parse_type_param b :=
  fun b => (allSpec toks src hr b).type_param

theorem parse_type_param_bound_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .type_param_bound parser.type_param.parse_type_param_bound b :=
  fun b => (allSpec toks src hr b).type_param_bound

theorem parse_type_param_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .type_param_default parser.type_param.parse_type_param_default b :=
  fun b => (allSpec toks src hr b).type_param_default

theorem parse_type_param_starred_default_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .type_param_starred_default parser.type_param.parse_type_param_starred_default b :=
  fun b => (allSpec toks src hr b).type_param_starred_default

theorem parse_real_number_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .real_number parser.pattern.parse_real_number b :=
  fun b => (allSpec toks src hr b).real_number

theorem parse_imaginary_number_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .imaginary_number parser.pattern.parse_imaginary_number b :=
  fun b => (allSpec toks src hr b).imaginary_number

theorem parse_signed_number_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .signed_number parser.pattern.parse_signed_number b :=
  fun b => (allSpec toks src hr b).signed_number

theorem parse_signed_real_number_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .signed_real_number parser.pattern.parse_signed_real_number b :=
  fun b => (allSpec toks src hr b).signed_real_number

theorem parse_complex_number_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .complex_number parser.pattern.parse_complex_number b :=
  fun b => (allSpec toks src hr b).complex_number

theorem parse_literal_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .literal_pattern parser.pattern.parse_literal_pattern b :=
  fun b => (allSpec toks src hr b).literal_pattern

theorem parse_literal_expr_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .literal_expr parser.pattern.parse_literal_expr b :=
  fun b => (allSpec toks src hr b).literal_expr

theorem parse_guard_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .guard parser.pattern.parse_guard b :=
  fun b => (allSpec toks src hr b).guard

theorem parse_subject_expr_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .subject_expr parser.pattern.parse_subject_expr b :=
  fun b => (allSpec toks src hr b).subject_expr

theorem parse_closed_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .closed_pattern parser.pattern.parse_closed_pattern b :=
  fun b => (allSpec toks src hr b).closed_pattern

theorem parse_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .pattern parser.pattern.parse_pattern b :=
  fun b => (allSpec toks src hr b).pattern

theorem parse_as_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .as_pattern parser.pattern.parse_as_pattern b :=
  fun b => (allSpec toks src hr b).as_pattern

theorem parse_or_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .or_pattern parser.pattern.parse_or_pattern b :=
  fun b => (allSpec toks src hr b).or_pattern

theorem parse_patterns_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .patterns parser.pattern.parse_patterns b :=
  fun b => (allSpec toks src hr b).patterns

theorem parse_case_block_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .case_block parser.pattern.parse_case_block b :=
  fun b => (allSpec toks src hr b).case_block

theorem parse_match_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, StmtSpec toks src .match_stmt parser.pattern.parse_match_stmt b :=
  fun b => (allSpec toks src hr b).match_stmt

theorem parse_attr_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .attr parser.pattern.parse_attr b :=
  fun b => (allSpec toks src hr b).attr

theorem parse_name_or_attr_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .name_or_attr parser.pattern.parse_name_or_attr b :=
  fun b => (allSpec toks src hr b).name_or_attr

theorem parse_pattern_capture_target_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .pattern_capture_target parser.pattern.parse_pattern_capture_target b :=
  fun b => (allSpec toks src hr b).pattern_capture_target

theorem parse_wildcard_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .wildcard_pattern parser.pattern.parse_wildcard_pattern b :=
  fun b => (allSpec toks src hr b).wildcard_pattern

theorem parse_capture_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .capture_pattern parser.pattern.parse_capture_pattern b :=
  fun b => (allSpec toks src hr b).capture_pattern

theorem parse_value_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .value_pattern parser.pattern.parse_value_pattern b :=
  fun b => (allSpec toks src hr b).value_pattern

theorem parse_group_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .group_pattern parser.pattern.parse_group_pattern b :=
  fun b => (allSpec toks src hr b).group_pattern

theorem parse_star_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .star_pattern parser.pattern.parse_star_pattern b :=
  fun b => (allSpec toks src hr b).star_pattern

theorem parse_maybe_star_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .maybe_star_pattern parser.pattern.parse_maybe_star_pattern b :=
  fun b => (allSpec toks src hr b).maybe_star_pattern

theorem parse_maybe_sequence_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .maybe_sequence_pattern parser.pattern.parse_maybe_sequence_pattern b :=
  fun b => (allSpec toks src hr b).maybe_sequence_pattern

theorem parse_open_sequence_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .open_sequence_pattern parser.pattern.parse_open_sequence_pattern b :=
  fun b => (allSpec toks src hr b).open_sequence_pattern

theorem parse_sequence_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .sequence_pattern parser.pattern.parse_sequence_pattern b :=
  fun b => (allSpec toks src hr b).sequence_pattern

theorem parse_mapping_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .mapping_pattern parser.pattern.parse_mapping_pattern b :=
  fun b => (allSpec toks src hr b).mapping_pattern

theorem parse_items_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .items_pattern parser.pattern.parse_items_pattern b :=
  fun b => (allSpec toks src hr b).items_pattern

theorem parse_key_value_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .key_value_pattern parser.pattern.parse_key_value_pattern b :=
  fun b => (allSpec toks src hr b).key_value_pattern

theorem parse_double_star_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .double_star_pattern parser.pattern.parse_double_star_pattern b :=
  fun b => (allSpec toks src hr b).double_star_pattern

theorem parse_class_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, RuleSpec toks src .class_pattern parser.pattern.parse_class_pattern b :=
  fun b => (allSpec toks src hr b).class_pattern

theorem parse_positional_patterns_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, ListSpec toks src .positional_patterns parser.pattern.parse_positional_patterns b :=
  fun b => (allSpec toks src hr b).positional_patterns

theorem parse_keyword_patterns_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .keyword_patterns parser.pattern.parse_keyword_patterns b :=
  fun b => (allSpec toks src hr b).keyword_patterns

theorem parse_keyword_pattern_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) :
    ∀ b, SpecG toks src .keyword_pattern parser.pattern.parse_keyword_pattern b :=
  fun b => (allSpec toks src hr b).keyword_pattern

end seedbed_python.parser
