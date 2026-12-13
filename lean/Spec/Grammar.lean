import Spec.Peg

namespace Spec

inductive Rule where
  | file
  | statements
  | statement
  | simple_stmts
  | simple_stmt
  | compound_stmt
  | assignment
  | annotated_rhs
  | augassign
  | return_stmt
  | raise_stmt
  | pass_stmt
  | break_stmt
  | continue_stmt
  | global_stmt
  | nonlocal_stmt
  | del_stmt
  | yield_stmt
  | assert_stmt
  | import_stmt
  | import_name
  | import_from
  | import_from_targets
  | import_from_as_names
  | import_from_as_name
  | dotted_as_names
  | dotted_as_name
  | dotted_name
  | block
  | decorators
  | class_def
  | class_def_raw
  | function_def
  | function_def_raw
  | params
  | parameters
  | slash_no_default
  | slash_with_default
  | star_etc
  | kwds
  | param_no_default
  | param_no_default_star_annotation
  | param_with_default
  | param_maybe_default
  | param
  | param_star_annotation
  | annotation
  | star_annotation
  | default
  | if_stmt
  | elif_stmt
  | else_block
  | while_stmt
  | for_stmt
  | with_stmt
  | with_item
  | try_stmt
  | except_block
  | except_star_block
  | finally_block
  | match_stmt
  | subject_expr
  | case_block
  | guard
  | patterns
  | pattern
  | as_pattern
  | or_pattern
  | closed_pattern
  | literal_pattern
  | literal_expr
  | complex_number
  | signed_number
  | signed_real_number
  | real_number
  | imaginary_number
  | capture_pattern
  | pattern_capture_target
  | wildcard_pattern
  | value_pattern
  | attr
  | name_or_attr
  | group_pattern
  | sequence_pattern
  | open_sequence_pattern
  | maybe_sequence_pattern
  | maybe_star_pattern
  | star_pattern
  | mapping_pattern
  | items_pattern
  | key_value_pattern
  | double_star_pattern
  | class_pattern
  | positional_patterns
  | keyword_patterns
  | keyword_pattern
  | type_alias
  | type_params
  | type_param_seq
  | type_param
  | type_param_bound
  | type_param_default
  | type_param_starred_default
  | expressions
  | expression
  | yield_expr
  | star_expressions
  | star_expression
  | star_named_expressions
  | star_named_expression
  | assignment_expression
  | named_expression
  | disjunction
  | conjunction
  | inversion
  | comparison
  | compare_op_bitwise_or_pair
  | eq_bitwise_or
  | noteq_bitwise_or
  | lte_bitwise_or
  | lt_bitwise_or
  | gte_bitwise_or
  | gt_bitwise_or
  | notin_bitwise_or
  | in_bitwise_or
  | isnot_bitwise_or
  | is_bitwise_or
  | bitwise_or
  | bitwise_xor
  | bitwise_and
  | shift_expr
  | sum
  | term
  | factor
  | power
  | await_primary
  | primary
  | slices
  | slice
  | atom
  | group
  | lambdef
  | lambda_params
  | lambda_parameters
  | lambda_slash_no_default
  | lambda_slash_with_default
  | lambda_star_etc
  | lambda_kwds
  | lambda_param_no_default
  | lambda_param_with_default
  | lambda_param_maybe_default
  | lambda_param
  | fstring_middle
  | fstring_replacement_field
  | fstring_conversion
  | fstring_full_format_spec
  | fstring_format_spec
  | fstring
  | tstring_format_spec_replacement_field
  | tstring_format_spec
  | tstring_full_format_spec
  | tstring_replacement_field
  | tstring_middle
  | tstring
  | string
  | strings
  | list
  | tuple
  | set
  | dict
  | double_starred_kvpairs
  | double_starred_kvpair
  | kvpair
  | for_if_clauses
  | for_if_clause
  | listcomp
  | setcomp
  | genexp
  | dictcomp
  | arguments
  | args
  | kwargs
  | starred_expression
  | kwarg_or_starred
  | kwarg_or_double_starred
  | star_targets
  | star_targets_list_seq
  | star_targets_tuple_seq
  | star_target
  | target_with_star_atom
  | star_atom
  | single_target
  | single_subscript_attribute_target
  | t_primary
  | t_lookahead
  | del_targets
  | del_target
  | del_t_atom
  | func_type_comment
  deriving DecidableEq, Repr

namespace Body

open Peg

def file : Peg Rule := rule
  [[opt (ref .statements), tok .EndOfFile]]

def statements : Peg Rule := rule
  [[plus (ref .statement)]]

def statement : Peg Rule := rule
  [ [ref .compound_stmt]
  , [ref .simple_stmts] ]

def simple_stmts : Peg Rule := rule
  [ [ref .simple_stmt, notAhead (tok .Semi), tok .Newline]
  , [gather (tok .Semi) (ref .simple_stmt), opt (tok .Semi), tok .Newline] ]

def simple_stmt : Peg Rule := rule
  [ [ref .assignment]
  , [ahead (soft (word "type")), ref .type_alias]
  , [ref .star_expressions]
  , [ahead (tok .KwReturn), ref .return_stmt]
  , [ahead (choice [tok .KwImport, tok .KwFrom]), ref .import_stmt]
  , [ahead (tok .KwRaise), ref .raise_stmt]
  , [ahead (tok .KwPass), ref .pass_stmt]
  , [ahead (tok .KwDel), ref .del_stmt]
  , [ahead (tok .KwYield), ref .yield_stmt]
  , [ahead (tok .KwAssert), ref .assert_stmt]
  , [ahead (tok .KwBreak), ref .break_stmt]
  , [ahead (tok .KwContinue), ref .continue_stmt]
  , [ahead (tok .KwGlobal), ref .global_stmt]
  , [ahead (tok .KwNonlocal), ref .nonlocal_stmt] ]

def compound_stmt : Peg Rule := rule
  [ [ahead (choice [tok .KwDef, tok .At, tok .KwAsync]), ref .function_def]
  , [ahead (tok .KwIf), ref .if_stmt]
  , [ahead (choice [tok .KwClass, tok .At]), ref .class_def]
  , [ahead (choice [tok .KwWith, tok .KwAsync]), ref .with_stmt]
  , [ahead (choice [tok .KwFor, tok .KwAsync]), ref .for_stmt]
  , [ahead (tok .KwTry), ref .try_stmt]
  , [ahead (tok .KwWhile), ref .while_stmt]
  , [ref .match_stmt] ]

def assignment : Peg Rule := rule
  [ [tok .Name, tok .Colon, ref .expression, opt (seq [tok .Equal, ref .annotated_rhs])]
  , [choice [seq [tok .Lpar, ref .single_target, tok .Rpar], ref .single_subscript_attribute_target], tok .Colon, ref .expression, opt (seq [tok .Equal, ref .annotated_rhs])]
  , [plus (seq [ref .star_targets, tok .Equal]), ref .annotated_rhs, notAhead (tok .Equal), opt never]
  , [ref .single_target, ref .augassign, cut, ref .annotated_rhs] ]

def annotated_rhs : Peg Rule := rule
  [ [ref .yield_expr]
  , [ref .star_expressions] ]

def augassign : Peg Rule := rule
  [ [tok .PlusEqual]
  , [tok .MinEqual]
  , [tok .StarEqual]
  , [tok .AtEqual]
  , [tok .SlashEqual]
  , [tok .PercentEqual]
  , [tok .AmperEqual]
  , [tok .VbarEqual]
  , [tok .CircumflexEqual]
  , [tok .LeftShiftEqual]
  , [tok .RightShiftEqual]
  , [tok .DoubleStarEqual]
  , [tok .DoubleSlashEqual] ]

def return_stmt : Peg Rule := rule
  [[tok .KwReturn, opt (ref .star_expressions)]]

def raise_stmt : Peg Rule := rule
  [ [tok .KwRaise, ref .expression, opt (seq [tok .KwFrom, ref .expression])]
  , [tok .KwRaise] ]

def pass_stmt : Peg Rule := rule
  [[tok .KwPass]]

def break_stmt : Peg Rule := rule
  [[tok .KwBreak]]

def continue_stmt : Peg Rule := rule
  [[tok .KwContinue]]

def global_stmt : Peg Rule := rule
  [[tok .KwGlobal, gather (tok .Comma) (tok .Name)]]

def nonlocal_stmt : Peg Rule := rule
  [[tok .KwNonlocal, gather (tok .Comma) (tok .Name)]]

def del_stmt : Peg Rule := rule
  [[tok .KwDel, ref .del_targets, ahead (choice [tok .Semi, tok .Newline])]]

def yield_stmt : Peg Rule := rule
  [[ref .yield_expr]]

def assert_stmt : Peg Rule := rule
  [[tok .KwAssert, ref .expression, opt (seq [tok .Comma, ref .expression])]]

def import_stmt : Peg Rule := rule
  [ [ref .import_name]
  , [ref .import_from] ]

def import_name : Peg Rule := rule
  [[tok .KwImport, ref .dotted_as_names]]

def import_from : Peg Rule := rule
  [ [tok .KwFrom, star (choice [tok .Dot, tok .Ellipsis]), ref .dotted_name, tok .KwImport, ref .import_from_targets]
  , [tok .KwFrom, plus (choice [tok .Dot, tok .Ellipsis]), tok .KwImport, ref .import_from_targets] ]

def import_from_targets : Peg Rule := rule
  [ [tok .Lpar, ref .import_from_as_names, opt (tok .Comma), tok .Rpar]
  , [ref .import_from_as_names, notAhead (tok .Comma)]
  , [tok .Star] ]

def import_from_as_names : Peg Rule := rule
  [[gather (tok .Comma) (ref .import_from_as_name)]]

def import_from_as_name : Peg Rule := rule
  [[tok .Name, opt (seq [tok .KwAs, tok .Name])]]

def dotted_as_names : Peg Rule := rule
  [[gather (tok .Comma) (ref .dotted_as_name)]]

def dotted_as_name : Peg Rule := rule
  [[ref .dotted_name, opt (seq [tok .KwAs, tok .Name])]]

def dotted_name : Peg Rule := rule
  [ [ref .dotted_name, tok .Dot, tok .Name]
  , [tok .Name] ]

def block : Peg Rule := rule
  [ [tok .Newline, tok .Indent, ref .statements, tok .Dedent]
  , [ref .simple_stmts] ]

def decorators : Peg Rule := rule
  [[plus (seq [tok .At, ref .named_expression, tok .Newline])]]

def class_def : Peg Rule := rule
  [ [ref .decorators, ref .class_def_raw]
  , [ref .class_def_raw] ]

def class_def_raw : Peg Rule := rule
  [[tok .KwClass, tok .Name, opt (ref .type_params), opt (seq [tok .Lpar, opt (ref .arguments), tok .Rpar]), tok .Colon, ref .block]]

def function_def : Peg Rule := rule
  [ [ref .decorators, ref .function_def_raw]
  , [ref .function_def_raw] ]

def function_def_raw : Peg Rule := rule
  [ [tok .KwDef, tok .Name, opt (ref .type_params), tok .Lpar, opt (ref .params), tok .Rpar, opt (seq [tok .Rarrow, ref .expression]), tok .Colon, opt (ref .func_type_comment), ref .block]
  , [tok .KwAsync, tok .KwDef, tok .Name, opt (ref .type_params), tok .Lpar, opt (ref .params), tok .Rpar, opt (seq [tok .Rarrow, ref .expression]), tok .Colon, opt (ref .func_type_comment), ref .block] ]

def params : Peg Rule := rule
  [[ref .parameters]]

def parameters : Peg Rule := rule
  [ [ref .slash_no_default, star (ref .param_no_default), star (ref .param_with_default), opt (ref .star_etc)]
  , [ref .slash_with_default, star (ref .param_with_default), opt (ref .star_etc)]
  , [plus (ref .param_no_default), star (ref .param_with_default), opt (ref .star_etc)]
  , [plus (ref .param_with_default), opt (ref .star_etc)]
  , [ref .star_etc] ]

def slash_no_default : Peg Rule := rule
  [ [plus (ref .param_no_default), tok .Slash, tok .Comma]
  , [plus (ref .param_no_default), tok .Slash, ahead (tok .Rpar)] ]

def slash_with_default : Peg Rule := rule
  [ [star (ref .param_no_default), plus (ref .param_with_default), tok .Slash, tok .Comma]
  , [star (ref .param_no_default), plus (ref .param_with_default), tok .Slash, ahead (tok .Rpar)] ]

def star_etc : Peg Rule := rule
  [ [tok .Star, ref .param_no_default, star (ref .param_maybe_default), opt (ref .kwds)]
  , [tok .Star, ref .param_no_default_star_annotation, star (ref .param_maybe_default), opt (ref .kwds)]
  , [tok .Star, tok .Comma, plus (ref .param_maybe_default), opt (ref .kwds)]
  , [ref .kwds] ]

def kwds : Peg Rule := rule
  [[tok .DoubleStar, ref .param_no_default]]

def param_no_default : Peg Rule := rule
  [ [ref .param, tok .Comma, opt never]
  , [ref .param, opt never, ahead (tok .Rpar)] ]

def param_no_default_star_annotation : Peg Rule := rule
  [ [ref .param_star_annotation, tok .Comma, opt never]
  , [ref .param_star_annotation, opt never, ahead (tok .Rpar)] ]

def param_with_default : Peg Rule := rule
  [ [ref .param, ref .default, tok .Comma, opt never]
  , [ref .param, ref .default, opt never, ahead (tok .Rpar)] ]

def param_maybe_default : Peg Rule := rule
  [ [ref .param, opt (ref .default), tok .Comma, opt never]
  , [ref .param, opt (ref .default), opt never, ahead (tok .Rpar)] ]

def param : Peg Rule := rule
  [[tok .Name, opt (ref .annotation)]]

def param_star_annotation : Peg Rule := rule
  [[tok .Name, ref .star_annotation]]

def annotation : Peg Rule := rule
  [[tok .Colon, ref .expression]]

def star_annotation : Peg Rule := rule
  [[tok .Colon, ref .star_expression]]

def default : Peg Rule := rule
  [[tok .Equal, ref .expression]]

def if_stmt : Peg Rule := rule
  [ [tok .KwIf, ref .named_expression, tok .Colon, ref .block, ref .elif_stmt]
  , [tok .KwIf, ref .named_expression, tok .Colon, ref .block, opt (ref .else_block)] ]

def elif_stmt : Peg Rule := rule
  [ [tok .KwElif, ref .named_expression, tok .Colon, ref .block, ref .elif_stmt]
  , [tok .KwElif, ref .named_expression, tok .Colon, ref .block, opt (ref .else_block)] ]

def else_block : Peg Rule := rule
  [[tok .KwElse, forced .Colon, ref .block]]

def while_stmt : Peg Rule := rule
  [[tok .KwWhile, ref .named_expression, tok .Colon, ref .block, opt (ref .else_block)]]

def for_stmt : Peg Rule := rule
  [ [tok .KwFor, ref .star_targets, tok .KwIn, cut, ref .star_expressions, tok .Colon, opt never, ref .block, opt (ref .else_block)]
  , [tok .KwAsync, tok .KwFor, ref .star_targets, tok .KwIn, cut, ref .star_expressions, tok .Colon, opt never, ref .block, opt (ref .else_block)] ]

def with_stmt : Peg Rule := rule
  [ [tok .KwWith, tok .Lpar, gather (tok .Comma) (ref .with_item), opt (tok .Comma), tok .Rpar, tok .Colon, opt never, ref .block]
  , [tok .KwWith, gather (tok .Comma) (ref .with_item), tok .Colon, opt never, ref .block]
  , [tok .KwAsync, tok .KwWith, tok .Lpar, gather (tok .Comma) (ref .with_item), opt (tok .Comma), tok .Rpar, tok .Colon, ref .block]
  , [tok .KwAsync, tok .KwWith, gather (tok .Comma) (ref .with_item), tok .Colon, opt never, ref .block] ]

def with_item : Peg Rule := rule
  [ [ref .expression, tok .KwAs, ref .star_target, ahead (choice [tok .Comma, tok .Rpar, tok .Colon])]
  , [ref .expression] ]

def try_stmt : Peg Rule := rule
  [ [tok .KwTry, forced .Colon, ref .block, ref .finally_block]
  , [tok .KwTry, forced .Colon, ref .block, plus (ref .except_block), opt (ref .else_block), opt (ref .finally_block)]
  , [tok .KwTry, forced .Colon, ref .block, plus (ref .except_star_block), opt (ref .else_block), opt (ref .finally_block)] ]

def except_block : Peg Rule := rule
  [ [tok .KwExcept, ref .expression, tok .Colon, ref .block]
  , [tok .KwExcept, ref .expression, tok .KwAs, tok .Name, tok .Colon, ref .block]
  , [tok .KwExcept, ref .expressions, tok .Colon, ref .block]
  , [tok .KwExcept, tok .Colon, ref .block] ]

def except_star_block : Peg Rule := rule
  [ [tok .KwExcept, tok .Star, ref .expression, tok .Colon, ref .block]
  , [tok .KwExcept, tok .Star, ref .expression, tok .KwAs, tok .Name, tok .Colon, ref .block]
  , [tok .KwExcept, tok .Star, ref .expressions, tok .Colon, ref .block] ]

def finally_block : Peg Rule := rule
  [[tok .KwFinally, forced .Colon, ref .block]]

def match_stmt : Peg Rule := rule
  [[soft (word "match"), ref .subject_expr, tok .Colon, tok .Newline, tok .Indent, plus (ref .case_block), tok .Dedent]]

def subject_expr : Peg Rule := rule
  [ [ref .star_named_expression, tok .Comma, opt (ref .star_named_expressions)]
  , [ref .named_expression] ]

def case_block : Peg Rule := rule
  [[soft (word "case"), ref .patterns, opt (ref .guard), tok .Colon, ref .block]]

def guard : Peg Rule := rule
  [[tok .KwIf, ref .named_expression]]

def patterns : Peg Rule := rule
  [ [ref .open_sequence_pattern]
  , [ref .pattern] ]

def pattern : Peg Rule := rule
  [ [ref .as_pattern]
  , [ref .or_pattern] ]

def as_pattern : Peg Rule := rule
  [[ref .or_pattern, tok .KwAs, ref .pattern_capture_target]]

def or_pattern : Peg Rule := rule
  [[gather (tok .Vbar) (ref .closed_pattern)]]

def closed_pattern : Peg Rule := rule
  [ [ref .literal_pattern]
  , [ref .capture_pattern]
  , [ref .wildcard_pattern]
  , [ref .value_pattern]
  , [ref .group_pattern]
  , [ref .sequence_pattern]
  , [ref .mapping_pattern]
  , [ref .class_pattern] ]

def literal_pattern : Peg Rule := rule
  [ [ref .signed_number, notAhead (choice [tok .Plus, tok .Minus])]
  , [ref .complex_number]
  , [ref .strings]
  , [tok .KwNone]
  , [tok .KwTrue]
  , [tok .KwFalse] ]

def literal_expr : Peg Rule := rule
  [ [ref .signed_number, notAhead (choice [tok .Plus, tok .Minus])]
  , [ref .complex_number]
  , [ahead (choice [tok .String, tok .FstringStart, tok .TstringStart]), ref .strings]
  , [tok .KwNone]
  , [tok .KwTrue]
  , [tok .KwFalse] ]

def complex_number : Peg Rule := rule
  [ [ref .signed_real_number, tok .Plus, ref .imaginary_number]
  , [ref .signed_real_number, tok .Minus, ref .imaginary_number] ]

def signed_number : Peg Rule := rule
  [ [tok .Number]
  , [tok .Minus, tok .Number] ]

def signed_real_number : Peg Rule := rule
  [ [ref .real_number]
  , [tok .Minus, ref .real_number] ]

def real_number : Peg Rule := rule
  [[tok .Number]]

def imaginary_number : Peg Rule := rule
  [[tok .Number]]

def capture_pattern : Peg Rule := rule
  [[ref .pattern_capture_target]]

def pattern_capture_target : Peg Rule := rule
  [[notAhead (soft (word "_")), tok .Name, notAhead (choice [tok .Dot, tok .Lpar, tok .Equal])]]

def wildcard_pattern : Peg Rule := rule
  [[soft (word "_"), notAhead (tok .Equal)]]

def value_pattern : Peg Rule := rule
  [[ref .attr, notAhead (choice [tok .Dot, tok .Lpar, tok .Equal])]]

def attr : Peg Rule := rule
  [[ref .name_or_attr, tok .Dot, tok .Name]]

def name_or_attr : Peg Rule := rule
  [ [ref .attr]
  , [tok .Name] ]

def group_pattern : Peg Rule := rule
  [[tok .Lpar, ref .pattern, tok .Rpar]]

def sequence_pattern : Peg Rule := rule
  [ [tok .Lsqb, opt (ref .maybe_sequence_pattern), tok .Rsqb]
  , [tok .Lpar, opt (ref .open_sequence_pattern), tok .Rpar] ]

def open_sequence_pattern : Peg Rule := rule
  [[ref .maybe_star_pattern, tok .Comma, opt (ref .maybe_sequence_pattern)]]

def maybe_sequence_pattern : Peg Rule := rule
  [[gather (tok .Comma) (ref .maybe_star_pattern), opt (tok .Comma)]]

def maybe_star_pattern : Peg Rule := rule
  [ [ref .star_pattern]
  , [ref .pattern] ]

def star_pattern : Peg Rule := rule
  [ [tok .Star, ref .pattern_capture_target]
  , [tok .Star, ref .wildcard_pattern] ]

def mapping_pattern : Peg Rule := rule
  [ [tok .Lbrace, tok .Rbrace]
  , [tok .Lbrace, ref .double_star_pattern, opt (tok .Comma), tok .Rbrace]
  , [tok .Lbrace, ref .items_pattern, tok .Comma, ref .double_star_pattern, opt (tok .Comma), tok .Rbrace]
  , [tok .Lbrace, ref .items_pattern, opt (tok .Comma), tok .Rbrace] ]

def items_pattern : Peg Rule := rule
  [[gather (tok .Comma) (ref .key_value_pattern)]]

def key_value_pattern : Peg Rule := rule
  [[choice [ref .literal_expr, ref .attr], tok .Colon, ref .pattern]]

def double_star_pattern : Peg Rule := rule
  [[tok .DoubleStar, ref .pattern_capture_target]]

def class_pattern : Peg Rule := rule
  [ [ref .name_or_attr, tok .Lpar, tok .Rpar]
  , [ref .name_or_attr, tok .Lpar, ref .positional_patterns, opt (tok .Comma), tok .Rpar]
  , [ref .name_or_attr, tok .Lpar, ref .keyword_patterns, opt (tok .Comma), tok .Rpar]
  , [ref .name_or_attr, tok .Lpar, ref .positional_patterns, tok .Comma, ref .keyword_patterns, opt (tok .Comma), tok .Rpar] ]

def positional_patterns : Peg Rule := rule
  [[gather (tok .Comma) (ref .pattern)]]

def keyword_patterns : Peg Rule := rule
  [[gather (tok .Comma) (ref .keyword_pattern)]]

def keyword_pattern : Peg Rule := rule
  [[tok .Name, tok .Equal, ref .pattern]]

def type_alias : Peg Rule := rule
  [[soft (word "type"), tok .Name, opt (ref .type_params), tok .Equal, ref .expression]]

def type_params : Peg Rule := rule
  [[tok .Lsqb, ref .type_param_seq, tok .Rsqb]]

def type_param_seq : Peg Rule := rule
  [[gather (tok .Comma) (ref .type_param), opt (tok .Comma)]]

def type_param : Peg Rule := rule
  [ [tok .Name, opt (ref .type_param_bound), opt (ref .type_param_default)]
  , [tok .Star, tok .Name, opt (ref .type_param_starred_default)]
  , [tok .DoubleStar, tok .Name, opt (ref .type_param_default)] ]

def type_param_bound : Peg Rule := rule
  [[tok .Colon, ref .expression]]

def type_param_default : Peg Rule := rule
  [[tok .Equal, ref .expression]]

def type_param_starred_default : Peg Rule := rule
  [[tok .Equal, ref .star_expression]]

def expressions : Peg Rule := rule
  [ [ref .expression, plus (seq [tok .Comma, ref .expression]), opt (tok .Comma)]
  , [ref .expression, tok .Comma]
  , [ref .expression] ]

def expression : Peg Rule := rule
  [ [ref .disjunction, tok .KwIf, ref .disjunction, tok .KwElse, ref .expression]
  , [ref .disjunction]
  , [ref .lambdef] ]

def yield_expr : Peg Rule := rule
  [ [tok .KwYield, tok .KwFrom, ref .expression]
  , [tok .KwYield, opt (ref .star_expressions)] ]

def star_expressions : Peg Rule := rule
  [ [ref .star_expression, plus (seq [tok .Comma, ref .star_expression]), opt (tok .Comma)]
  , [ref .star_expression, tok .Comma]
  , [ref .star_expression] ]

def star_expression : Peg Rule := rule
  [ [tok .Star, ref .bitwise_or]
  , [ref .expression] ]

def star_named_expressions : Peg Rule := rule
  [[gather (tok .Comma) (ref .star_named_expression), opt (tok .Comma)]]

def star_named_expression : Peg Rule := rule
  [ [tok .Star, ref .bitwise_or]
  , [ref .named_expression] ]

def assignment_expression : Peg Rule := rule
  [[tok .Name, tok .ColonEqual, cut, ref .expression]]

def named_expression : Peg Rule := rule
  [ [ref .assignment_expression]
  , [ref .expression, notAhead (tok .ColonEqual)] ]

def disjunction : Peg Rule := rule
  [ [ref .conjunction, plus (seq [tok .KwOr, ref .conjunction])]
  , [ref .conjunction] ]

def conjunction : Peg Rule := rule
  [ [ref .inversion, plus (seq [tok .KwAnd, ref .inversion])]
  , [ref .inversion] ]

def inversion : Peg Rule := rule
  [ [tok .KwNot, ref .inversion]
  , [ref .comparison] ]

def comparison : Peg Rule := rule
  [ [ref .bitwise_or, plus (ref .compare_op_bitwise_or_pair)]
  , [ref .bitwise_or] ]

def compare_op_bitwise_or_pair : Peg Rule := rule
  [ [ref .eq_bitwise_or]
  , [ref .noteq_bitwise_or]
  , [ref .lte_bitwise_or]
  , [ref .lt_bitwise_or]
  , [ref .gte_bitwise_or]
  , [ref .gt_bitwise_or]
  , [ref .notin_bitwise_or]
  , [ref .in_bitwise_or]
  , [ref .isnot_bitwise_or]
  , [ref .is_bitwise_or] ]

def eq_bitwise_or : Peg Rule := rule
  [[tok .EqEqual, ref .bitwise_or]]

def noteq_bitwise_or : Peg Rule := rule
  [[tok .NotEqual, ref .bitwise_or]]

def lte_bitwise_or : Peg Rule := rule
  [[tok .LessEqual, ref .bitwise_or]]

def lt_bitwise_or : Peg Rule := rule
  [[tok .Less, ref .bitwise_or]]

def gte_bitwise_or : Peg Rule := rule
  [[tok .GreaterEqual, ref .bitwise_or]]

def gt_bitwise_or : Peg Rule := rule
  [[tok .Greater, ref .bitwise_or]]

def notin_bitwise_or : Peg Rule := rule
  [[tok .KwNot, tok .KwIn, ref .bitwise_or]]

def in_bitwise_or : Peg Rule := rule
  [[tok .KwIn, ref .bitwise_or]]

def isnot_bitwise_or : Peg Rule := rule
  [[tok .KwIs, tok .KwNot, ref .bitwise_or]]

def is_bitwise_or : Peg Rule := rule
  [[tok .KwIs, ref .bitwise_or]]

def bitwise_or : Peg Rule := rule
  [ [ref .bitwise_or, tok .Vbar, ref .bitwise_xor]
  , [ref .bitwise_xor] ]

def bitwise_xor : Peg Rule := rule
  [ [ref .bitwise_xor, tok .Circumflex, ref .bitwise_and]
  , [ref .bitwise_and] ]

def bitwise_and : Peg Rule := rule
  [ [ref .bitwise_and, tok .Amper, ref .shift_expr]
  , [ref .shift_expr] ]

def shift_expr : Peg Rule := rule
  [ [ref .shift_expr, tok .LeftShift, ref .sum]
  , [ref .shift_expr, tok .RightShift, ref .sum]
  , [ref .sum] ]

def sum : Peg Rule := rule
  [ [ref .sum, tok .Plus, ref .term]
  , [ref .sum, tok .Minus, ref .term]
  , [ref .term] ]

def term : Peg Rule := rule
  [ [ref .term, tok .Star, ref .factor]
  , [ref .term, tok .Slash, ref .factor]
  , [ref .term, tok .DoubleSlash, ref .factor]
  , [ref .term, tok .Percent, ref .factor]
  , [ref .term, tok .At, ref .factor]
  , [ref .factor] ]

def factor : Peg Rule := rule
  [ [tok .Plus, ref .factor]
  , [tok .Minus, ref .factor]
  , [tok .Tilde, ref .factor]
  , [ref .power] ]

def power : Peg Rule := rule
  [ [ref .await_primary, tok .DoubleStar, ref .factor]
  , [ref .await_primary] ]

def await_primary : Peg Rule := rule
  [ [tok .KwAwait, ref .primary]
  , [ref .primary] ]

def primary : Peg Rule := rule
  [ [ref .primary, tok .Dot, tok .Name]
  , [ref .primary, ref .genexp]
  , [ref .primary, tok .Lpar, opt (ref .arguments), tok .Rpar]
  , [ref .primary, tok .Lsqb, ref .slices, tok .Rsqb]
  , [ref .atom] ]

def slices : Peg Rule := rule
  [ [ref .slice, notAhead (tok .Comma)]
  , [gather (tok .Comma) (choice [ref .slice, ref .starred_expression]), opt (tok .Comma)] ]

def slice : Peg Rule := rule
  [ [opt (ref .expression), tok .Colon, opt (ref .expression), opt (seq [tok .Colon, opt (ref .expression)])]
  , [ref .named_expression] ]

def atom : Peg Rule := rule
  [ [tok .Name]
  , [tok .KwTrue]
  , [tok .KwFalse]
  , [tok .KwNone]
  , [ahead (choice [tok .String, tok .FstringStart, tok .TstringStart]), ref .strings]
  , [tok .Number]
  , [ahead (tok .Lpar), choice [ref .tuple, ref .group, ref .genexp]]
  , [ahead (tok .Lsqb), choice [ref .list, ref .listcomp]]
  , [ahead (tok .Lbrace), choice [ref .dict, ref .set, ref .dictcomp, ref .setcomp]]
  , [tok .Ellipsis] ]

def group : Peg Rule := rule
  [[tok .Lpar, choice [ref .yield_expr, ref .named_expression], tok .Rpar]]

def lambdef : Peg Rule := rule
  [[tok .KwLambda, opt (ref .lambda_params), tok .Colon, ref .expression]]

def lambda_params : Peg Rule := rule
  [[ref .lambda_parameters]]

def lambda_parameters : Peg Rule := rule
  [ [ref .lambda_slash_no_default, star (ref .lambda_param_no_default), star (ref .lambda_param_with_default), opt (ref .lambda_star_etc)]
  , [ref .lambda_slash_with_default, star (ref .lambda_param_with_default), opt (ref .lambda_star_etc)]
  , [plus (ref .lambda_param_no_default), star (ref .lambda_param_with_default), opt (ref .lambda_star_etc)]
  , [plus (ref .lambda_param_with_default), opt (ref .lambda_star_etc)]
  , [ref .lambda_star_etc] ]

def lambda_slash_no_default : Peg Rule := rule
  [ [plus (ref .lambda_param_no_default), tok .Slash, tok .Comma]
  , [plus (ref .lambda_param_no_default), tok .Slash, ahead (tok .Colon)] ]

def lambda_slash_with_default : Peg Rule := rule
  [ [star (ref .lambda_param_no_default), plus (ref .lambda_param_with_default), tok .Slash, tok .Comma]
  , [star (ref .lambda_param_no_default), plus (ref .lambda_param_with_default), tok .Slash, ahead (tok .Colon)] ]

def lambda_star_etc : Peg Rule := rule
  [ [tok .Star, ref .lambda_param_no_default, star (ref .lambda_param_maybe_default), opt (ref .lambda_kwds)]
  , [tok .Star, tok .Comma, plus (ref .lambda_param_maybe_default), opt (ref .lambda_kwds)]
  , [ref .lambda_kwds] ]

def lambda_kwds : Peg Rule := rule
  [[tok .DoubleStar, ref .lambda_param_no_default]]

def lambda_param_no_default : Peg Rule := rule
  [ [ref .lambda_param, tok .Comma]
  , [ref .lambda_param, ahead (tok .Colon)] ]

def lambda_param_with_default : Peg Rule := rule
  [ [ref .lambda_param, ref .default, tok .Comma]
  , [ref .lambda_param, ref .default, ahead (tok .Colon)] ]

def lambda_param_maybe_default : Peg Rule := rule
  [ [ref .lambda_param, opt (ref .default), tok .Comma]
  , [ref .lambda_param, opt (ref .default), ahead (tok .Colon)] ]

def lambda_param : Peg Rule := rule
  [[tok .Name]]

def fstring_middle : Peg Rule := rule
  [ [ref .fstring_replacement_field]
  , [tok .FstringMiddle] ]

def fstring_replacement_field : Peg Rule := rule
  [[tok .Lbrace, ref .annotated_rhs, opt (tok .Equal), opt (ref .fstring_conversion), opt (ref .fstring_full_format_spec), tok .Rbrace]]

def fstring_conversion : Peg Rule := rule
  [[tok .Exclamation, tok .Name]]

def fstring_full_format_spec : Peg Rule := rule
  [[tok .Colon, star (ref .fstring_format_spec)]]

def fstring_format_spec : Peg Rule := rule
  [ [tok .FstringMiddle]
  , [ref .fstring_replacement_field] ]

def fstring : Peg Rule := rule
  [[tok .FstringStart, star (ref .fstring_middle), tok .FstringEnd]]

def tstring_format_spec_replacement_field : Peg Rule := rule
  [[tok .Lbrace, ref .annotated_rhs, opt (tok .Equal), opt (ref .fstring_conversion), opt (ref .tstring_full_format_spec), tok .Rbrace]]

def tstring_format_spec : Peg Rule := rule
  [ [tok .TstringMiddle]
  , [ref .tstring_format_spec_replacement_field] ]

def tstring_full_format_spec : Peg Rule := rule
  [[tok .Colon, star (ref .tstring_format_spec)]]

def tstring_replacement_field : Peg Rule := rule
  [[tok .Lbrace, ref .annotated_rhs, opt (tok .Equal), opt (ref .fstring_conversion), opt (ref .tstring_full_format_spec), tok .Rbrace]]

def tstring_middle : Peg Rule := rule
  [ [ref .tstring_replacement_field]
  , [tok .TstringMiddle] ]

def tstring : Peg Rule := rule
  [[tok .TstringStart, star (ref .tstring_middle), tok .TstringEnd]]

def string : Peg Rule := rule
  [[tok .String]]

def strings : Peg Rule := rule
  [ [plus (choice [ref .fstring, ref .string])]
  , [plus (ref .tstring)] ]

def list : Peg Rule := rule
  [[tok .Lsqb, opt (ref .star_named_expressions), tok .Rsqb]]

def tuple : Peg Rule := rule
  [[tok .Lpar, opt (seq [ref .star_named_expression, tok .Comma, opt (ref .star_named_expressions)]), tok .Rpar]]

def set : Peg Rule := rule
  [[tok .Lbrace, ref .star_named_expressions, tok .Rbrace]]

def dict : Peg Rule := rule
  [[tok .Lbrace, opt (ref .double_starred_kvpairs), tok .Rbrace]]

def double_starred_kvpairs : Peg Rule := rule
  [[gather (tok .Comma) (ref .double_starred_kvpair), opt (tok .Comma)]]

def double_starred_kvpair : Peg Rule := rule
  [ [tok .DoubleStar, ref .bitwise_or]
  , [ref .kvpair] ]

def kvpair : Peg Rule := rule
  [[ref .expression, tok .Colon, ref .expression]]

def for_if_clauses : Peg Rule := rule
  [[plus (ref .for_if_clause)]]

def for_if_clause : Peg Rule := rule
  [ [tok .KwAsync, tok .KwFor, ref .star_targets, tok .KwIn, cut, ref .disjunction, star (seq [tok .KwIf, ref .disjunction])]
  , [tok .KwFor, ref .star_targets, tok .KwIn, cut, ref .disjunction, star (seq [tok .KwIf, ref .disjunction])] ]

def listcomp : Peg Rule := rule
  [[tok .Lsqb, ref .named_expression, ref .for_if_clauses, tok .Rsqb]]

def setcomp : Peg Rule := rule
  [[tok .Lbrace, ref .named_expression, ref .for_if_clauses, tok .Rbrace]]

def genexp : Peg Rule := rule
  [[tok .Lpar, choice [ref .assignment_expression, seq [ref .expression, notAhead (tok .ColonEqual)]], ref .for_if_clauses, tok .Rpar]]

def dictcomp : Peg Rule := rule
  [[tok .Lbrace, ref .kvpair, ref .for_if_clauses, tok .Rbrace]]

def arguments : Peg Rule := rule
  [[ref .args, opt (tok .Comma), ahead (tok .Rpar)]]

def args : Peg Rule := rule
  [ [gather (tok .Comma) (choice [ref .starred_expression, seq [choice [ref .assignment_expression, seq [ref .expression, notAhead (tok .ColonEqual)]], notAhead (tok .Equal)]]), opt (seq [tok .Comma, ref .kwargs])]
  , [ref .kwargs] ]

def kwargs : Peg Rule := rule
  [ [gather (tok .Comma) (ref .kwarg_or_starred), tok .Comma, gather (tok .Comma) (ref .kwarg_or_double_starred)]
  , [gather (tok .Comma) (ref .kwarg_or_starred)]
  , [gather (tok .Comma) (ref .kwarg_or_double_starred)] ]

def starred_expression : Peg Rule := rule
  [[tok .Star, ref .expression]]

def kwarg_or_starred : Peg Rule := rule
  [ [tok .Name, tok .Equal, ref .expression]
  , [ref .starred_expression] ]

def kwarg_or_double_starred : Peg Rule := rule
  [ [tok .Name, tok .Equal, ref .expression]
  , [tok .DoubleStar, ref .expression] ]

def star_targets : Peg Rule := rule
  [ [ref .star_target, notAhead (tok .Comma)]
  , [ref .star_target, star (seq [tok .Comma, ref .star_target]), opt (tok .Comma)] ]

def star_targets_list_seq : Peg Rule := rule
  [[gather (tok .Comma) (ref .star_target), opt (tok .Comma)]]

def star_targets_tuple_seq : Peg Rule := rule
  [ [ref .star_target, plus (seq [tok .Comma, ref .star_target]), opt (tok .Comma)]
  , [ref .star_target, tok .Comma] ]

def star_target : Peg Rule := rule
  [ [tok .Star, seq [notAhead (tok .Star), ref .star_target]]
  , [ref .target_with_star_atom] ]

def target_with_star_atom : Peg Rule := rule
  [ [ref .t_primary, tok .Dot, tok .Name, notAhead (ref .t_lookahead)]
  , [ref .t_primary, tok .Lsqb, ref .slices, tok .Rsqb, notAhead (ref .t_lookahead)]
  , [ref .star_atom] ]

def star_atom : Peg Rule := rule
  [ [tok .Name]
  , [tok .Lpar, ref .target_with_star_atom, tok .Rpar]
  , [tok .Lpar, opt (ref .star_targets_tuple_seq), tok .Rpar]
  , [tok .Lsqb, opt (ref .star_targets_list_seq), tok .Rsqb] ]

def single_target : Peg Rule := rule
  [ [ref .single_subscript_attribute_target]
  , [tok .Name]
  , [tok .Lpar, ref .single_target, tok .Rpar] ]

def single_subscript_attribute_target : Peg Rule := rule
  [ [ref .t_primary, tok .Dot, tok .Name, notAhead (ref .t_lookahead)]
  , [ref .t_primary, tok .Lsqb, ref .slices, tok .Rsqb, notAhead (ref .t_lookahead)] ]

def t_primary : Peg Rule := rule
  [ [ref .t_primary, tok .Dot, tok .Name, ahead (ref .t_lookahead)]
  , [ref .t_primary, tok .Lsqb, ref .slices, tok .Rsqb, ahead (ref .t_lookahead)]
  , [ref .t_primary, ref .genexp, ahead (ref .t_lookahead)]
  , [ref .t_primary, tok .Lpar, opt (ref .arguments), tok .Rpar, ahead (ref .t_lookahead)]
  , [ref .atom, ahead (ref .t_lookahead)] ]

def t_lookahead : Peg Rule := rule
  [ [tok .Lpar]
  , [tok .Lsqb]
  , [tok .Dot] ]

def del_targets : Peg Rule := rule
  [[gather (tok .Comma) (ref .del_target), opt (tok .Comma)]]

def del_target : Peg Rule := rule
  [ [ref .t_primary, tok .Dot, tok .Name, notAhead (ref .t_lookahead)]
  , [ref .t_primary, tok .Lsqb, ref .slices, tok .Rsqb, notAhead (ref .t_lookahead)]
  , [ref .del_t_atom] ]

def del_t_atom : Peg Rule := rule
  [ [tok .Name]
  , [tok .Lpar, ref .del_target, tok .Rpar]
  , [tok .Lpar, opt (ref .del_targets), tok .Rpar]
  , [tok .Lsqb, opt (ref .del_targets), tok .Rsqb] ]

def func_type_comment : Peg Rule := rule
  [ [tok .Newline, never, ahead (seq [tok .Newline, tok .Indent])]
  , [never] ]

end Body

def Rule.body : Rule → Peg Rule
  | .file => Body.file
  | .statements => Body.statements
  | .statement => Body.statement
  | .simple_stmts => Body.simple_stmts
  | .simple_stmt => Body.simple_stmt
  | .compound_stmt => Body.compound_stmt
  | .assignment => Body.assignment
  | .annotated_rhs => Body.annotated_rhs
  | .augassign => Body.augassign
  | .return_stmt => Body.return_stmt
  | .raise_stmt => Body.raise_stmt
  | .pass_stmt => Body.pass_stmt
  | .break_stmt => Body.break_stmt
  | .continue_stmt => Body.continue_stmt
  | .global_stmt => Body.global_stmt
  | .nonlocal_stmt => Body.nonlocal_stmt
  | .del_stmt => Body.del_stmt
  | .yield_stmt => Body.yield_stmt
  | .assert_stmt => Body.assert_stmt
  | .import_stmt => Body.import_stmt
  | .import_name => Body.import_name
  | .import_from => Body.import_from
  | .import_from_targets => Body.import_from_targets
  | .import_from_as_names => Body.import_from_as_names
  | .import_from_as_name => Body.import_from_as_name
  | .dotted_as_names => Body.dotted_as_names
  | .dotted_as_name => Body.dotted_as_name
  | .dotted_name => Body.dotted_name
  | .block => Body.block
  | .decorators => Body.decorators
  | .class_def => Body.class_def
  | .class_def_raw => Body.class_def_raw
  | .function_def => Body.function_def
  | .function_def_raw => Body.function_def_raw
  | .params => Body.params
  | .parameters => Body.parameters
  | .slash_no_default => Body.slash_no_default
  | .slash_with_default => Body.slash_with_default
  | .star_etc => Body.star_etc
  | .kwds => Body.kwds
  | .param_no_default => Body.param_no_default
  | .param_no_default_star_annotation => Body.param_no_default_star_annotation
  | .param_with_default => Body.param_with_default
  | .param_maybe_default => Body.param_maybe_default
  | .param => Body.param
  | .param_star_annotation => Body.param_star_annotation
  | .annotation => Body.annotation
  | .star_annotation => Body.star_annotation
  | .default => Body.default
  | .if_stmt => Body.if_stmt
  | .elif_stmt => Body.elif_stmt
  | .else_block => Body.else_block
  | .while_stmt => Body.while_stmt
  | .for_stmt => Body.for_stmt
  | .with_stmt => Body.with_stmt
  | .with_item => Body.with_item
  | .try_stmt => Body.try_stmt
  | .except_block => Body.except_block
  | .except_star_block => Body.except_star_block
  | .finally_block => Body.finally_block
  | .match_stmt => Body.match_stmt
  | .subject_expr => Body.subject_expr
  | .case_block => Body.case_block
  | .guard => Body.guard
  | .patterns => Body.patterns
  | .pattern => Body.pattern
  | .as_pattern => Body.as_pattern
  | .or_pattern => Body.or_pattern
  | .closed_pattern => Body.closed_pattern
  | .literal_pattern => Body.literal_pattern
  | .literal_expr => Body.literal_expr
  | .complex_number => Body.complex_number
  | .signed_number => Body.signed_number
  | .signed_real_number => Body.signed_real_number
  | .real_number => Body.real_number
  | .imaginary_number => Body.imaginary_number
  | .capture_pattern => Body.capture_pattern
  | .pattern_capture_target => Body.pattern_capture_target
  | .wildcard_pattern => Body.wildcard_pattern
  | .value_pattern => Body.value_pattern
  | .attr => Body.attr
  | .name_or_attr => Body.name_or_attr
  | .group_pattern => Body.group_pattern
  | .sequence_pattern => Body.sequence_pattern
  | .open_sequence_pattern => Body.open_sequence_pattern
  | .maybe_sequence_pattern => Body.maybe_sequence_pattern
  | .maybe_star_pattern => Body.maybe_star_pattern
  | .star_pattern => Body.star_pattern
  | .mapping_pattern => Body.mapping_pattern
  | .items_pattern => Body.items_pattern
  | .key_value_pattern => Body.key_value_pattern
  | .double_star_pattern => Body.double_star_pattern
  | .class_pattern => Body.class_pattern
  | .positional_patterns => Body.positional_patterns
  | .keyword_patterns => Body.keyword_patterns
  | .keyword_pattern => Body.keyword_pattern
  | .type_alias => Body.type_alias
  | .type_params => Body.type_params
  | .type_param_seq => Body.type_param_seq
  | .type_param => Body.type_param
  | .type_param_bound => Body.type_param_bound
  | .type_param_default => Body.type_param_default
  | .type_param_starred_default => Body.type_param_starred_default
  | .expressions => Body.expressions
  | .expression => Body.expression
  | .yield_expr => Body.yield_expr
  | .star_expressions => Body.star_expressions
  | .star_expression => Body.star_expression
  | .star_named_expressions => Body.star_named_expressions
  | .star_named_expression => Body.star_named_expression
  | .assignment_expression => Body.assignment_expression
  | .named_expression => Body.named_expression
  | .disjunction => Body.disjunction
  | .conjunction => Body.conjunction
  | .inversion => Body.inversion
  | .comparison => Body.comparison
  | .compare_op_bitwise_or_pair => Body.compare_op_bitwise_or_pair
  | .eq_bitwise_or => Body.eq_bitwise_or
  | .noteq_bitwise_or => Body.noteq_bitwise_or
  | .lte_bitwise_or => Body.lte_bitwise_or
  | .lt_bitwise_or => Body.lt_bitwise_or
  | .gte_bitwise_or => Body.gte_bitwise_or
  | .gt_bitwise_or => Body.gt_bitwise_or
  | .notin_bitwise_or => Body.notin_bitwise_or
  | .in_bitwise_or => Body.in_bitwise_or
  | .isnot_bitwise_or => Body.isnot_bitwise_or
  | .is_bitwise_or => Body.is_bitwise_or
  | .bitwise_or => Body.bitwise_or
  | .bitwise_xor => Body.bitwise_xor
  | .bitwise_and => Body.bitwise_and
  | .shift_expr => Body.shift_expr
  | .sum => Body.sum
  | .term => Body.term
  | .factor => Body.factor
  | .power => Body.power
  | .await_primary => Body.await_primary
  | .primary => Body.primary
  | .slices => Body.slices
  | .slice => Body.slice
  | .atom => Body.atom
  | .group => Body.group
  | .lambdef => Body.lambdef
  | .lambda_params => Body.lambda_params
  | .lambda_parameters => Body.lambda_parameters
  | .lambda_slash_no_default => Body.lambda_slash_no_default
  | .lambda_slash_with_default => Body.lambda_slash_with_default
  | .lambda_star_etc => Body.lambda_star_etc
  | .lambda_kwds => Body.lambda_kwds
  | .lambda_param_no_default => Body.lambda_param_no_default
  | .lambda_param_with_default => Body.lambda_param_with_default
  | .lambda_param_maybe_default => Body.lambda_param_maybe_default
  | .lambda_param => Body.lambda_param
  | .fstring_middle => Body.fstring_middle
  | .fstring_replacement_field => Body.fstring_replacement_field
  | .fstring_conversion => Body.fstring_conversion
  | .fstring_full_format_spec => Body.fstring_full_format_spec
  | .fstring_format_spec => Body.fstring_format_spec
  | .fstring => Body.fstring
  | .tstring_format_spec_replacement_field => Body.tstring_format_spec_replacement_field
  | .tstring_format_spec => Body.tstring_format_spec
  | .tstring_full_format_spec => Body.tstring_full_format_spec
  | .tstring_replacement_field => Body.tstring_replacement_field
  | .tstring_middle => Body.tstring_middle
  | .tstring => Body.tstring
  | .string => Body.string
  | .strings => Body.strings
  | .list => Body.list
  | .tuple => Body.tuple
  | .set => Body.set
  | .dict => Body.dict
  | .double_starred_kvpairs => Body.double_starred_kvpairs
  | .double_starred_kvpair => Body.double_starred_kvpair
  | .kvpair => Body.kvpair
  | .for_if_clauses => Body.for_if_clauses
  | .for_if_clause => Body.for_if_clause
  | .listcomp => Body.listcomp
  | .setcomp => Body.setcomp
  | .genexp => Body.genexp
  | .dictcomp => Body.dictcomp
  | .arguments => Body.arguments
  | .args => Body.args
  | .kwargs => Body.kwargs
  | .starred_expression => Body.starred_expression
  | .kwarg_or_starred => Body.kwarg_or_starred
  | .kwarg_or_double_starred => Body.kwarg_or_double_starred
  | .star_targets => Body.star_targets
  | .star_targets_list_seq => Body.star_targets_list_seq
  | .star_targets_tuple_seq => Body.star_targets_tuple_seq
  | .star_target => Body.star_target
  | .target_with_star_atom => Body.target_with_star_atom
  | .star_atom => Body.star_atom
  | .single_target => Body.single_target
  | .single_subscript_attribute_target => Body.single_subscript_attribute_target
  | .t_primary => Body.t_primary
  | .t_lookahead => Body.t_lookahead
  | .del_targets => Body.del_targets
  | .del_target => Body.del_target
  | .del_t_atom => Body.del_t_atom
  | .func_type_comment => Body.func_type_comment

def Rule.leftRecursive : Rule → Bool
  | .file => false
  | .statements => false
  | .statement => false
  | .simple_stmts => false
  | .simple_stmt => false
  | .compound_stmt => false
  | .assignment => false
  | .annotated_rhs => false
  | .augassign => false
  | .return_stmt => false
  | .raise_stmt => false
  | .pass_stmt => false
  | .break_stmt => false
  | .continue_stmt => false
  | .global_stmt => false
  | .nonlocal_stmt => false
  | .del_stmt => false
  | .yield_stmt => false
  | .assert_stmt => false
  | .import_stmt => false
  | .import_name => false
  | .import_from => false
  | .import_from_targets => false
  | .import_from_as_names => false
  | .import_from_as_name => false
  | .dotted_as_names => false
  | .dotted_as_name => false
  | .dotted_name => true
  | .block => false
  | .decorators => false
  | .class_def => false
  | .class_def_raw => false
  | .function_def => false
  | .function_def_raw => false
  | .params => false
  | .parameters => false
  | .slash_no_default => false
  | .slash_with_default => false
  | .star_etc => false
  | .kwds => false
  | .param_no_default => false
  | .param_no_default_star_annotation => false
  | .param_with_default => false
  | .param_maybe_default => false
  | .param => false
  | .param_star_annotation => false
  | .annotation => false
  | .star_annotation => false
  | .default => false
  | .if_stmt => false
  | .elif_stmt => false
  | .else_block => false
  | .while_stmt => false
  | .for_stmt => false
  | .with_stmt => false
  | .with_item => false
  | .try_stmt => false
  | .except_block => false
  | .except_star_block => false
  | .finally_block => false
  | .match_stmt => false
  | .subject_expr => false
  | .case_block => false
  | .guard => false
  | .patterns => false
  | .pattern => false
  | .as_pattern => false
  | .or_pattern => false
  | .closed_pattern => false
  | .literal_pattern => false
  | .literal_expr => false
  | .complex_number => false
  | .signed_number => false
  | .signed_real_number => false
  | .real_number => false
  | .imaginary_number => false
  | .capture_pattern => false
  | .pattern_capture_target => false
  | .wildcard_pattern => false
  | .value_pattern => false
  | .attr => true
  | .name_or_attr => false
  | .group_pattern => false
  | .sequence_pattern => false
  | .open_sequence_pattern => false
  | .maybe_sequence_pattern => false
  | .maybe_star_pattern => false
  | .star_pattern => false
  | .mapping_pattern => false
  | .items_pattern => false
  | .key_value_pattern => false
  | .double_star_pattern => false
  | .class_pattern => false
  | .positional_patterns => false
  | .keyword_patterns => false
  | .keyword_pattern => false
  | .type_alias => false
  | .type_params => false
  | .type_param_seq => false
  | .type_param => false
  | .type_param_bound => false
  | .type_param_default => false
  | .type_param_starred_default => false
  | .expressions => false
  | .expression => false
  | .yield_expr => false
  | .star_expressions => false
  | .star_expression => false
  | .star_named_expressions => false
  | .star_named_expression => false
  | .assignment_expression => false
  | .named_expression => false
  | .disjunction => false
  | .conjunction => false
  | .inversion => false
  | .comparison => false
  | .compare_op_bitwise_or_pair => false
  | .eq_bitwise_or => false
  | .noteq_bitwise_or => false
  | .lte_bitwise_or => false
  | .lt_bitwise_or => false
  | .gte_bitwise_or => false
  | .gt_bitwise_or => false
  | .notin_bitwise_or => false
  | .in_bitwise_or => false
  | .isnot_bitwise_or => false
  | .is_bitwise_or => false
  | .bitwise_or => true
  | .bitwise_xor => true
  | .bitwise_and => true
  | .shift_expr => true
  | .sum => true
  | .term => true
  | .factor => false
  | .power => false
  | .await_primary => false
  | .primary => true
  | .slices => false
  | .slice => false
  | .atom => false
  | .group => false
  | .lambdef => false
  | .lambda_params => false
  | .lambda_parameters => false
  | .lambda_slash_no_default => false
  | .lambda_slash_with_default => false
  | .lambda_star_etc => false
  | .lambda_kwds => false
  | .lambda_param_no_default => false
  | .lambda_param_with_default => false
  | .lambda_param_maybe_default => false
  | .lambda_param => false
  | .fstring_middle => false
  | .fstring_replacement_field => false
  | .fstring_conversion => false
  | .fstring_full_format_spec => false
  | .fstring_format_spec => false
  | .fstring => false
  | .tstring_format_spec_replacement_field => false
  | .tstring_format_spec => false
  | .tstring_full_format_spec => false
  | .tstring_replacement_field => false
  | .tstring_middle => false
  | .tstring => false
  | .string => false
  | .strings => false
  | .list => false
  | .tuple => false
  | .set => false
  | .dict => false
  | .double_starred_kvpairs => false
  | .double_starred_kvpair => false
  | .kvpair => false
  | .for_if_clauses => false
  | .for_if_clause => false
  | .listcomp => false
  | .setcomp => false
  | .genexp => false
  | .dictcomp => false
  | .arguments => false
  | .args => false
  | .kwargs => false
  | .starred_expression => false
  | .kwarg_or_starred => false
  | .kwarg_or_double_starred => false
  | .star_targets => false
  | .star_targets_list_seq => false
  | .star_targets_tuple_seq => false
  | .star_target => false
  | .target_with_star_atom => false
  | .star_atom => false
  | .single_target => false
  | .single_subscript_attribute_target => false
  | .t_primary => true
  | .t_lookahead => false
  | .del_targets => false
  | .del_target => false
  | .del_t_atom => false
  | .func_type_comment => false

def Rule.leader : Rule → Option Rule
  | .file => none
  | .statements => none
  | .statement => none
  | .simple_stmts => none
  | .simple_stmt => none
  | .compound_stmt => none
  | .assignment => none
  | .annotated_rhs => none
  | .augassign => none
  | .return_stmt => none
  | .raise_stmt => none
  | .pass_stmt => none
  | .break_stmt => none
  | .continue_stmt => none
  | .global_stmt => none
  | .nonlocal_stmt => none
  | .del_stmt => none
  | .yield_stmt => none
  | .assert_stmt => none
  | .import_stmt => none
  | .import_name => none
  | .import_from => none
  | .import_from_targets => none
  | .import_from_as_names => none
  | .import_from_as_name => none
  | .dotted_as_names => none
  | .dotted_as_name => none
  | .dotted_name => some .dotted_name
  | .block => none
  | .decorators => none
  | .class_def => none
  | .class_def_raw => none
  | .function_def => none
  | .function_def_raw => none
  | .params => none
  | .parameters => none
  | .slash_no_default => none
  | .slash_with_default => none
  | .star_etc => none
  | .kwds => none
  | .param_no_default => none
  | .param_no_default_star_annotation => none
  | .param_with_default => none
  | .param_maybe_default => none
  | .param => none
  | .param_star_annotation => none
  | .annotation => none
  | .star_annotation => none
  | .default => none
  | .if_stmt => none
  | .elif_stmt => none
  | .else_block => none
  | .while_stmt => none
  | .for_stmt => none
  | .with_stmt => none
  | .with_item => none
  | .try_stmt => none
  | .except_block => none
  | .except_star_block => none
  | .finally_block => none
  | .match_stmt => none
  | .subject_expr => none
  | .case_block => none
  | .guard => none
  | .patterns => none
  | .pattern => none
  | .as_pattern => none
  | .or_pattern => none
  | .closed_pattern => none
  | .literal_pattern => none
  | .literal_expr => none
  | .complex_number => none
  | .signed_number => none
  | .signed_real_number => none
  | .real_number => none
  | .imaginary_number => none
  | .capture_pattern => none
  | .pattern_capture_target => none
  | .wildcard_pattern => none
  | .value_pattern => none
  | .attr => some .attr
  | .name_or_attr => some .attr
  | .group_pattern => none
  | .sequence_pattern => none
  | .open_sequence_pattern => none
  | .maybe_sequence_pattern => none
  | .maybe_star_pattern => none
  | .star_pattern => none
  | .mapping_pattern => none
  | .items_pattern => none
  | .key_value_pattern => none
  | .double_star_pattern => none
  | .class_pattern => none
  | .positional_patterns => none
  | .keyword_patterns => none
  | .keyword_pattern => none
  | .type_alias => none
  | .type_params => none
  | .type_param_seq => none
  | .type_param => none
  | .type_param_bound => none
  | .type_param_default => none
  | .type_param_starred_default => none
  | .expressions => none
  | .expression => none
  | .yield_expr => none
  | .star_expressions => none
  | .star_expression => none
  | .star_named_expressions => none
  | .star_named_expression => none
  | .assignment_expression => none
  | .named_expression => none
  | .disjunction => none
  | .conjunction => none
  | .inversion => none
  | .comparison => none
  | .compare_op_bitwise_or_pair => none
  | .eq_bitwise_or => none
  | .noteq_bitwise_or => none
  | .lte_bitwise_or => none
  | .lt_bitwise_or => none
  | .gte_bitwise_or => none
  | .gt_bitwise_or => none
  | .notin_bitwise_or => none
  | .in_bitwise_or => none
  | .isnot_bitwise_or => none
  | .is_bitwise_or => none
  | .bitwise_or => some .bitwise_or
  | .bitwise_xor => some .bitwise_xor
  | .bitwise_and => some .bitwise_and
  | .shift_expr => some .shift_expr
  | .sum => some .sum
  | .term => some .term
  | .factor => none
  | .power => none
  | .await_primary => none
  | .primary => some .primary
  | .slices => none
  | .slice => none
  | .atom => none
  | .group => none
  | .lambdef => none
  | .lambda_params => none
  | .lambda_parameters => none
  | .lambda_slash_no_default => none
  | .lambda_slash_with_default => none
  | .lambda_star_etc => none
  | .lambda_kwds => none
  | .lambda_param_no_default => none
  | .lambda_param_with_default => none
  | .lambda_param_maybe_default => none
  | .lambda_param => none
  | .fstring_middle => none
  | .fstring_replacement_field => none
  | .fstring_conversion => none
  | .fstring_full_format_spec => none
  | .fstring_format_spec => none
  | .fstring => none
  | .tstring_format_spec_replacement_field => none
  | .tstring_format_spec => none
  | .tstring_full_format_spec => none
  | .tstring_replacement_field => none
  | .tstring_middle => none
  | .tstring => none
  | .string => none
  | .strings => none
  | .list => none
  | .tuple => none
  | .set => none
  | .dict => none
  | .double_starred_kvpairs => none
  | .double_starred_kvpair => none
  | .kvpair => none
  | .for_if_clauses => none
  | .for_if_clause => none
  | .listcomp => none
  | .setcomp => none
  | .genexp => none
  | .dictcomp => none
  | .arguments => none
  | .args => none
  | .kwargs => none
  | .starred_expression => none
  | .kwarg_or_starred => none
  | .kwarg_or_double_starred => none
  | .star_targets => none
  | .star_targets_list_seq => none
  | .star_targets_tuple_seq => none
  | .star_target => none
  | .target_with_star_atom => none
  | .star_atom => none
  | .single_target => none
  | .single_subscript_attribute_target => none
  | .t_primary => some .t_primary
  | .t_lookahead => none
  | .del_targets => none
  | .del_target => none
  | .del_t_atom => none
  | .func_type_comment => none

def Rule.memoised : Rule → Bool
  | .file => false
  | .statements => false
  | .statement => false
  | .simple_stmts => false
  | .simple_stmt => true
  | .compound_stmt => false
  | .assignment => false
  | .annotated_rhs => false
  | .augassign => false
  | .return_stmt => false
  | .raise_stmt => false
  | .pass_stmt => false
  | .break_stmt => false
  | .continue_stmt => false
  | .global_stmt => false
  | .nonlocal_stmt => false
  | .del_stmt => false
  | .yield_stmt => false
  | .assert_stmt => false
  | .import_stmt => false
  | .import_name => false
  | .import_from => false
  | .import_from_targets => false
  | .import_from_as_names => false
  | .import_from_as_name => false
  | .dotted_as_names => false
  | .dotted_as_name => false
  | .dotted_name => false
  | .block => true
  | .decorators => false
  | .class_def => false
  | .class_def_raw => false
  | .function_def => false
  | .function_def_raw => false
  | .params => false
  | .parameters => false
  | .slash_no_default => false
  | .slash_with_default => false
  | .star_etc => false
  | .kwds => false
  | .param_no_default => false
  | .param_no_default_star_annotation => false
  | .param_with_default => false
  | .param_maybe_default => false
  | .param => false
  | .param_star_annotation => false
  | .annotation => false
  | .star_annotation => false
  | .default => false
  | .if_stmt => false
  | .elif_stmt => false
  | .else_block => false
  | .while_stmt => false
  | .for_stmt => false
  | .with_stmt => false
  | .with_item => false
  | .try_stmt => false
  | .except_block => false
  | .except_star_block => false
  | .finally_block => false
  | .match_stmt => false
  | .subject_expr => false
  | .case_block => false
  | .guard => false
  | .patterns => false
  | .pattern => false
  | .as_pattern => false
  | .or_pattern => false
  | .closed_pattern => true
  | .literal_pattern => false
  | .literal_expr => false
  | .complex_number => false
  | .signed_number => false
  | .signed_real_number => false
  | .real_number => false
  | .imaginary_number => false
  | .capture_pattern => false
  | .pattern_capture_target => false
  | .wildcard_pattern => false
  | .value_pattern => false
  | .attr => false
  | .name_or_attr => false
  | .group_pattern => false
  | .sequence_pattern => false
  | .open_sequence_pattern => false
  | .maybe_sequence_pattern => false
  | .maybe_star_pattern => false
  | .star_pattern => true
  | .mapping_pattern => false
  | .items_pattern => false
  | .key_value_pattern => false
  | .double_star_pattern => false
  | .class_pattern => false
  | .positional_patterns => false
  | .keyword_patterns => false
  | .keyword_pattern => false
  | .type_alias => false
  | .type_params => false
  | .type_param_seq => false
  | .type_param => true
  | .type_param_bound => false
  | .type_param_default => false
  | .type_param_starred_default => false
  | .expressions => false
  | .expression => true
  | .yield_expr => false
  | .star_expressions => false
  | .star_expression => true
  | .star_named_expressions => false
  | .star_named_expression => false
  | .assignment_expression => false
  | .named_expression => false
  | .disjunction => true
  | .conjunction => true
  | .inversion => true
  | .comparison => false
  | .compare_op_bitwise_or_pair => false
  | .eq_bitwise_or => false
  | .noteq_bitwise_or => false
  | .lte_bitwise_or => false
  | .lt_bitwise_or => false
  | .gte_bitwise_or => false
  | .gt_bitwise_or => false
  | .notin_bitwise_or => false
  | .in_bitwise_or => false
  | .isnot_bitwise_or => false
  | .is_bitwise_or => false
  | .bitwise_or => false
  | .bitwise_xor => false
  | .bitwise_and => false
  | .shift_expr => false
  | .sum => false
  | .term => false
  | .factor => true
  | .power => false
  | .await_primary => true
  | .primary => false
  | .slices => false
  | .slice => false
  | .atom => false
  | .group => false
  | .lambdef => false
  | .lambda_params => false
  | .lambda_parameters => false
  | .lambda_slash_no_default => false
  | .lambda_slash_with_default => false
  | .lambda_star_etc => false
  | .lambda_kwds => false
  | .lambda_param_no_default => false
  | .lambda_param_with_default => false
  | .lambda_param_maybe_default => false
  | .lambda_param => false
  | .fstring_middle => false
  | .fstring_replacement_field => false
  | .fstring_conversion => false
  | .fstring_full_format_spec => false
  | .fstring_format_spec => false
  | .fstring => false
  | .tstring_format_spec_replacement_field => false
  | .tstring_format_spec => false
  | .tstring_full_format_spec => false
  | .tstring_replacement_field => false
  | .tstring_middle => false
  | .tstring => true
  | .string => false
  | .strings => true
  | .list => false
  | .tuple => false
  | .set => false
  | .dict => false
  | .double_starred_kvpairs => false
  | .double_starred_kvpair => false
  | .kvpair => false
  | .for_if_clauses => false
  | .for_if_clause => false
  | .listcomp => false
  | .setcomp => false
  | .genexp => false
  | .dictcomp => false
  | .arguments => true
  | .args => false
  | .kwargs => false
  | .starred_expression => false
  | .kwarg_or_starred => false
  | .kwarg_or_double_starred => false
  | .star_targets => false
  | .star_targets_list_seq => false
  | .star_targets_tuple_seq => false
  | .star_target => true
  | .target_with_star_atom => true
  | .star_atom => false
  | .single_target => false
  | .single_subscript_attribute_target => false
  | .t_primary => false
  | .t_lookahead => false
  | .del_targets => false
  | .del_target => true
  | .del_t_atom => false
  | .func_type_comment => false

def Rule.all : List Rule :=
  [ .file
  , .statements
  , .statement
  , .simple_stmts
  , .simple_stmt
  , .compound_stmt
  , .assignment
  , .annotated_rhs
  , .augassign
  , .return_stmt
  , .raise_stmt
  , .pass_stmt
  , .break_stmt
  , .continue_stmt
  , .global_stmt
  , .nonlocal_stmt
  , .del_stmt
  , .yield_stmt
  , .assert_stmt
  , .import_stmt
  , .import_name
  , .import_from
  , .import_from_targets
  , .import_from_as_names
  , .import_from_as_name
  , .dotted_as_names
  , .dotted_as_name
  , .dotted_name
  , .block
  , .decorators
  , .class_def
  , .class_def_raw
  , .function_def
  , .function_def_raw
  , .params
  , .parameters
  , .slash_no_default
  , .slash_with_default
  , .star_etc
  , .kwds
  , .param_no_default
  , .param_no_default_star_annotation
  , .param_with_default
  , .param_maybe_default
  , .param
  , .param_star_annotation
  , .annotation
  , .star_annotation
  , .default
  , .if_stmt
  , .elif_stmt
  , .else_block
  , .while_stmt
  , .for_stmt
  , .with_stmt
  , .with_item
  , .try_stmt
  , .except_block
  , .except_star_block
  , .finally_block
  , .match_stmt
  , .subject_expr
  , .case_block
  , .guard
  , .patterns
  , .pattern
  , .as_pattern
  , .or_pattern
  , .closed_pattern
  , .literal_pattern
  , .literal_expr
  , .complex_number
  , .signed_number
  , .signed_real_number
  , .real_number
  , .imaginary_number
  , .capture_pattern
  , .pattern_capture_target
  , .wildcard_pattern
  , .value_pattern
  , .attr
  , .name_or_attr
  , .group_pattern
  , .sequence_pattern
  , .open_sequence_pattern
  , .maybe_sequence_pattern
  , .maybe_star_pattern
  , .star_pattern
  , .mapping_pattern
  , .items_pattern
  , .key_value_pattern
  , .double_star_pattern
  , .class_pattern
  , .positional_patterns
  , .keyword_patterns
  , .keyword_pattern
  , .type_alias
  , .type_params
  , .type_param_seq
  , .type_param
  , .type_param_bound
  , .type_param_default
  , .type_param_starred_default
  , .expressions
  , .expression
  , .yield_expr
  , .star_expressions
  , .star_expression
  , .star_named_expressions
  , .star_named_expression
  , .assignment_expression
  , .named_expression
  , .disjunction
  , .conjunction
  , .inversion
  , .comparison
  , .compare_op_bitwise_or_pair
  , .eq_bitwise_or
  , .noteq_bitwise_or
  , .lte_bitwise_or
  , .lt_bitwise_or
  , .gte_bitwise_or
  , .gt_bitwise_or
  , .notin_bitwise_or
  , .in_bitwise_or
  , .isnot_bitwise_or
  , .is_bitwise_or
  , .bitwise_or
  , .bitwise_xor
  , .bitwise_and
  , .shift_expr
  , .sum
  , .term
  , .factor
  , .power
  , .await_primary
  , .primary
  , .slices
  , .slice
  , .atom
  , .group
  , .lambdef
  , .lambda_params
  , .lambda_parameters
  , .lambda_slash_no_default
  , .lambda_slash_with_default
  , .lambda_star_etc
  , .lambda_kwds
  , .lambda_param_no_default
  , .lambda_param_with_default
  , .lambda_param_maybe_default
  , .lambda_param
  , .fstring_middle
  , .fstring_replacement_field
  , .fstring_conversion
  , .fstring_full_format_spec
  , .fstring_format_spec
  , .fstring
  , .tstring_format_spec_replacement_field
  , .tstring_format_spec
  , .tstring_full_format_spec
  , .tstring_replacement_field
  , .tstring_middle
  , .tstring
  , .string
  , .strings
  , .list
  , .tuple
  , .set
  , .dict
  , .double_starred_kvpairs
  , .double_starred_kvpair
  , .kvpair
  , .for_if_clauses
  , .for_if_clause
  , .listcomp
  , .setcomp
  , .genexp
  , .dictcomp
  , .arguments
  , .args
  , .kwargs
  , .starred_expression
  , .kwarg_or_starred
  , .kwarg_or_double_starred
  , .star_targets
  , .star_targets_list_seq
  , .star_targets_tuple_seq
  , .star_target
  , .target_with_star_atom
  , .star_atom
  , .single_target
  , .single_subscript_attribute_target
  , .t_primary
  , .t_lookahead
  , .del_targets
  , .del_target
  , .del_t_atom
  , .func_type_comment ]

def Rule.count : Nat := Rule.all.length

def Rule.rank : Rule → Bool → Nat
  | .file, _ => 26
  | .statements, _ => 25
  | .statement, _ => 24
  | .simple_stmts, _ => 23
  | .simple_stmt, _ => 22
  | .compound_stmt, _ => 2
  | .assignment, _ => 21
  | .annotated_rhs, _ => 20
  | .augassign, _ => 0
  | .return_stmt, _ => 0
  | .raise_stmt, _ => 0
  | .pass_stmt, _ => 0
  | .break_stmt, _ => 0
  | .continue_stmt, _ => 0
  | .global_stmt, _ => 0
  | .nonlocal_stmt, _ => 0
  | .del_stmt, _ => 0
  | .yield_stmt, _ => 1
  | .assert_stmt, _ => 0
  | .import_stmt, _ => 1
  | .import_name, _ => 0
  | .import_from, _ => 0
  | .import_from_targets, _ => 2
  | .import_from_as_names, _ => 1
  | .import_from_as_name, _ => 0
  | .dotted_as_names, _ => 2
  | .dotted_as_name, _ => 1
  | .dotted_name, _ => 0
  | .block, _ => 24
  | .decorators, _ => 0
  | .class_def, _ => 1
  | .class_def_raw, _ => 0
  | .function_def, _ => 1
  | .function_def_raw, _ => 0
  | .params, _ => 4
  | .parameters, _ => 3
  | .slash_no_default, _ => 2
  | .slash_with_default, _ => 2
  | .star_etc, _ => 1
  | .kwds, _ => 0
  | .param_no_default, _ => 1
  | .param_no_default_star_annotation, _ => 1
  | .param_with_default, _ => 1
  | .param_maybe_default, _ => 1
  | .param, _ => 0
  | .param_star_annotation, _ => 0
  | .annotation, _ => 0
  | .star_annotation, _ => 0
  | .default, _ => 0
  | .if_stmt, _ => 0
  | .elif_stmt, _ => 0
  | .else_block, _ => 0
  | .while_stmt, _ => 0
  | .for_stmt, _ => 0
  | .with_stmt, _ => 0
  | .with_item, _ => 18
  | .try_stmt, _ => 0
  | .except_block, _ => 0
  | .except_star_block, _ => 0
  | .finally_block, _ => 0
  | .match_stmt, _ => 0
  | .subject_expr, _ => 20
  | .case_block, _ => 0
  | .guard, _ => 0
  | .patterns, _ => 10
  | .pattern, _ => 7
  | .as_pattern, _ => 6
  | .or_pattern, _ => 5
  | .closed_pattern, _ => 4
  | .literal_pattern, _ => 3
  | .literal_expr, _ => 3
  | .complex_number, _ => 2
  | .signed_number, _ => 0
  | .signed_real_number, _ => 1
  | .real_number, _ => 0
  | .imaginary_number, _ => 0
  | .capture_pattern, _ => 1
  | .pattern_capture_target, _ => 0
  | .wildcard_pattern, _ => 0
  | .value_pattern, _ => 2
  | .attr, _ => 1
  | .name_or_attr, false => 2
  | .name_or_attr, true => 0
  | .group_pattern, _ => 0
  | .sequence_pattern, _ => 0
  | .open_sequence_pattern, _ => 9
  | .maybe_sequence_pattern, _ => 9
  | .maybe_star_pattern, _ => 8
  | .star_pattern, _ => 0
  | .mapping_pattern, _ => 0
  | .items_pattern, _ => 5
  | .key_value_pattern, _ => 4
  | .double_star_pattern, _ => 0
  | .class_pattern, _ => 3
  | .positional_patterns, _ => 8
  | .keyword_patterns, _ => 1
  | .keyword_pattern, _ => 0
  | .type_alias, _ => 0
  | .type_params, _ => 0
  | .type_param_seq, _ => 1
  | .type_param, _ => 0
  | .type_param_bound, _ => 0
  | .type_param_default, _ => 0
  | .type_param_starred_default, _ => 0
  | .expressions, _ => 18
  | .expression, _ => 17
  | .yield_expr, _ => 0
  | .star_expressions, _ => 19
  | .star_expression, _ => 18
  | .star_named_expressions, _ => 20
  | .star_named_expression, _ => 19
  | .assignment_expression, _ => 0
  | .named_expression, _ => 18
  | .disjunction, _ => 16
  | .conjunction, _ => 15
  | .inversion, _ => 14
  | .comparison, _ => 13
  | .compare_op_bitwise_or_pair, _ => 1
  | .eq_bitwise_or, _ => 0
  | .noteq_bitwise_or, _ => 0
  | .lte_bitwise_or, _ => 0
  | .lt_bitwise_or, _ => 0
  | .gte_bitwise_or, _ => 0
  | .gt_bitwise_or, _ => 0
  | .notin_bitwise_or, _ => 0
  | .in_bitwise_or, _ => 0
  | .isnot_bitwise_or, _ => 0
  | .is_bitwise_or, _ => 0
  | .bitwise_or, _ => 12
  | .bitwise_xor, _ => 11
  | .bitwise_and, _ => 10
  | .shift_expr, _ => 9
  | .sum, _ => 8
  | .term, _ => 7
  | .factor, _ => 6
  | .power, _ => 5
  | .await_primary, _ => 4
  | .primary, _ => 3
  | .slices, _ => 20
  | .slice, _ => 19
  | .atom, _ => 2
  | .group, _ => 0
  | .lambdef, _ => 0
  | .lambda_params, _ => 4
  | .lambda_parameters, _ => 3
  | .lambda_slash_no_default, _ => 2
  | .lambda_slash_with_default, _ => 2
  | .lambda_star_etc, _ => 1
  | .lambda_kwds, _ => 0
  | .lambda_param_no_default, _ => 1
  | .lambda_param_with_default, _ => 1
  | .lambda_param_maybe_default, _ => 1
  | .lambda_param, _ => 0
  | .fstring_middle, _ => 1
  | .fstring_replacement_field, _ => 0
  | .fstring_conversion, _ => 0
  | .fstring_full_format_spec, _ => 0
  | .fstring_format_spec, _ => 1
  | .fstring, _ => 0
  | .tstring_format_spec_replacement_field, _ => 0
  | .tstring_format_spec, _ => 1
  | .tstring_full_format_spec, _ => 0
  | .tstring_replacement_field, _ => 0
  | .tstring_middle, _ => 1
  | .tstring, _ => 0
  | .string, _ => 0
  | .strings, _ => 1
  | .list, _ => 0
  | .tuple, _ => 0
  | .set, _ => 0
  | .dict, _ => 0
  | .double_starred_kvpairs, _ => 20
  | .double_starred_kvpair, _ => 19
  | .kvpair, _ => 18
  | .for_if_clauses, _ => 1
  | .for_if_clause, _ => 0
  | .listcomp, _ => 0
  | .setcomp, _ => 0
  | .genexp, _ => 0
  | .dictcomp, _ => 0
  | .arguments, _ => 19
  | .args, _ => 18
  | .kwargs, _ => 2
  | .starred_expression, _ => 0
  | .kwarg_or_starred, _ => 1
  | .kwarg_or_double_starred, _ => 0
  | .star_targets, _ => 6
  | .star_targets_list_seq, _ => 6
  | .star_targets_tuple_seq, _ => 6
  | .star_target, _ => 5
  | .target_with_star_atom, _ => 4
  | .star_atom, _ => 0
  | .single_target, _ => 5
  | .single_subscript_attribute_target, _ => 4
  | .t_primary, _ => 3
  | .t_lookahead, _ => 0
  | .del_targets, _ => 5
  | .del_target, _ => 4
  | .del_t_atom, _ => 0
  | .func_type_comment, _ => 0

def Rule.advances : Rule → Bool
  | .file => true
  | .statements => true
  | .statement => true
  | .simple_stmts => true
  | .simple_stmt => true
  | .compound_stmt => true
  | .assignment => true
  | .annotated_rhs => true
  | .augassign => true
  | .return_stmt => true
  | .raise_stmt => true
  | .pass_stmt => true
  | .break_stmt => true
  | .continue_stmt => true
  | .global_stmt => true
  | .nonlocal_stmt => true
  | .del_stmt => true
  | .yield_stmt => true
  | .assert_stmt => true
  | .import_stmt => true
  | .import_name => true
  | .import_from => true
  | .import_from_targets => true
  | .import_from_as_names => true
  | .import_from_as_name => true
  | .dotted_as_names => true
  | .dotted_as_name => true
  | .dotted_name => true
  | .block => true
  | .decorators => true
  | .class_def => true
  | .class_def_raw => true
  | .function_def => true
  | .function_def_raw => true
  | .params => true
  | .parameters => true
  | .slash_no_default => true
  | .slash_with_default => true
  | .star_etc => true
  | .kwds => true
  | .param_no_default => true
  | .param_no_default_star_annotation => true
  | .param_with_default => true
  | .param_maybe_default => true
  | .param => true
  | .param_star_annotation => true
  | .annotation => true
  | .star_annotation => true
  | .default => true
  | .if_stmt => true
  | .elif_stmt => true
  | .else_block => true
  | .while_stmt => true
  | .for_stmt => true
  | .with_stmt => true
  | .with_item => true
  | .try_stmt => true
  | .except_block => true
  | .except_star_block => true
  | .finally_block => true
  | .match_stmt => true
  | .subject_expr => true
  | .case_block => true
  | .guard => true
  | .patterns => true
  | .pattern => true
  | .as_pattern => true
  | .or_pattern => true
  | .closed_pattern => true
  | .literal_pattern => true
  | .literal_expr => true
  | .complex_number => true
  | .signed_number => true
  | .signed_real_number => true
  | .real_number => true
  | .imaginary_number => true
  | .capture_pattern => true
  | .pattern_capture_target => true
  | .wildcard_pattern => true
  | .value_pattern => true
  | .attr => true
  | .name_or_attr => true
  | .group_pattern => true
  | .sequence_pattern => true
  | .open_sequence_pattern => true
  | .maybe_sequence_pattern => true
  | .maybe_star_pattern => true
  | .star_pattern => true
  | .mapping_pattern => true
  | .items_pattern => true
  | .key_value_pattern => true
  | .double_star_pattern => true
  | .class_pattern => true
  | .positional_patterns => true
  | .keyword_patterns => true
  | .keyword_pattern => true
  | .type_alias => true
  | .type_params => true
  | .type_param_seq => true
  | .type_param => true
  | .type_param_bound => true
  | .type_param_default => true
  | .type_param_starred_default => true
  | .expressions => true
  | .expression => true
  | .yield_expr => true
  | .star_expressions => true
  | .star_expression => true
  | .star_named_expressions => true
  | .star_named_expression => true
  | .assignment_expression => true
  | .named_expression => true
  | .disjunction => true
  | .conjunction => true
  | .inversion => true
  | .comparison => true
  | .compare_op_bitwise_or_pair => true
  | .eq_bitwise_or => true
  | .noteq_bitwise_or => true
  | .lte_bitwise_or => true
  | .lt_bitwise_or => true
  | .gte_bitwise_or => true
  | .gt_bitwise_or => true
  | .notin_bitwise_or => true
  | .in_bitwise_or => true
  | .isnot_bitwise_or => true
  | .is_bitwise_or => true
  | .bitwise_or => true
  | .bitwise_xor => true
  | .bitwise_and => true
  | .shift_expr => true
  | .sum => true
  | .term => true
  | .factor => true
  | .power => true
  | .await_primary => true
  | .primary => true
  | .slices => true
  | .slice => true
  | .atom => true
  | .group => true
  | .lambdef => true
  | .lambda_params => true
  | .lambda_parameters => true
  | .lambda_slash_no_default => true
  | .lambda_slash_with_default => true
  | .lambda_star_etc => true
  | .lambda_kwds => true
  | .lambda_param_no_default => true
  | .lambda_param_with_default => true
  | .lambda_param_maybe_default => true
  | .lambda_param => true
  | .fstring_middle => true
  | .fstring_replacement_field => true
  | .fstring_conversion => true
  | .fstring_full_format_spec => true
  | .fstring_format_spec => true
  | .fstring => true
  | .tstring_format_spec_replacement_field => true
  | .tstring_format_spec => true
  | .tstring_full_format_spec => true
  | .tstring_replacement_field => true
  | .tstring_middle => true
  | .tstring => true
  | .string => true
  | .strings => true
  | .list => true
  | .tuple => true
  | .set => true
  | .dict => true
  | .double_starred_kvpairs => true
  | .double_starred_kvpair => true
  | .kvpair => true
  | .for_if_clauses => true
  | .for_if_clause => true
  | .listcomp => true
  | .setcomp => true
  | .genexp => true
  | .dictcomp => true
  | .arguments => true
  | .args => true
  | .kwargs => true
  | .starred_expression => true
  | .kwarg_or_starred => true
  | .kwarg_or_double_starred => true
  | .star_targets => true
  | .star_targets_list_seq => true
  | .star_targets_tuple_seq => true
  | .star_target => true
  | .target_with_star_atom => true
  | .star_atom => true
  | .single_target => true
  | .single_subscript_attribute_target => true
  | .t_primary => true
  | .t_lookahead => true
  | .del_targets => true
  | .del_target => true
  | .del_t_atom => true
  | .func_type_comment => true

end Spec
