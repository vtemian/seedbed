import Spec.TypeScript.Inventory

namespace Proofs.TypeScript

structure Implementation where
  rule : Spec.TypeScript.Rule
  choices : List (Spec.TypeScript.Alternative rule)
  functionName : Lean.Name

def implementations : List Implementation :=
  [⟨.line_terminator_sequence,
    [⟨"cr", by decide⟩, ⟨"crlf", by decide⟩, ⟨"lf", by decide⟩,
     ⟨"ls", by decide⟩, ⟨"ps", by decide⟩],
    `seedbed_typescript.scanner.scan_line_terminator_sequence⟩,
   ⟨.utf8_sequence,
    [⟨"ascii", by decide⟩, ⟨"two_byte", by decide⟩,
     ⟨"three_byte", by decide⟩, ⟨"four_byte", by decide⟩],
    `seedbed_typescript.scanner.utf8.scan_utf8_sequence⟩,
   ⟨.source_character, [⟨"scalar", by decide⟩],
    `seedbed_typescript.scanner.utf8.scan_source_character⟩,
   ⟨.type_parameter, [⟨"plain", by decide⟩], `seedbed_typescript.parser.types.parse_type_parameter⟩,
   ⟨.type_parameters, [⟨"list", by decide⟩], `seedbed_typescript.parser.types.parse_type_parameters⟩,
   ⟨.type, [⟨"number", by decide⟩, ⟨"reference", by decide⟩], `seedbed_typescript.parser.types.parse_type⟩,
   ⟨.type_arguments, [⟨"list", by decide⟩], `seedbed_typescript.parser.types.parse_type_arguments⟩,
   ⟨.annotation, [⟨"colon", by decide⟩], `seedbed_typescript.parser.types.parse_annotation⟩,
   ⟨.parameter_list, [⟨"parameters", by decide⟩], `seedbed_typescript.parser.types.parse_parameter_list⟩,
   ⟨.expression, [⟨"assignment", by decide⟩],
    `seedbed_typescript.parser.expression.parse_expression⟩,
   ⟨.conditional_expression, [⟨"binary", by decide⟩],
    `seedbed_typescript.parser.expression.parse_conditional_expression⟩,
   ⟨.assignment_expression, [⟨"arrow", by decide⟩, ⟨"conditional", by decide⟩],
    `seedbed_typescript.parser.expression.parse_assignment_expression⟩,
   ⟨.concise_body, [⟨"expression", by decide⟩],
    `seedbed_typescript.parser.expression.parse_concise_body⟩,
   ⟨.arrow_function, [⟨"generic", by decide⟩],
    `seedbed_typescript.parser.expression.parse_arrow_function⟩,
   ⟨.shift, [⟨"operand", by decide⟩, ⟨"right", by decide⟩],
    `seedbed_typescript.parser.binary.parse_shift⟩,
   ⟨.multiplicative, [⟨"divide", by decide⟩, ⟨"operand", by decide⟩],
    `seedbed_typescript.parser.binary.parse_multiplicative⟩,
   ⟨.primary_expression,
    [⟨"group", by decide⟩, ⟨"integer", by decide⟩, ⟨"jsx", by decide⟩,
     ⟨"name", by decide⟩, ⟨"regex", by decide⟩],
    `seedbed_typescript.parser.postfix.parse_primary_expression⟩,
   ⟨.left_hand_side, [⟨"call", by decide⟩, ⟨"primary", by decide⟩, ⟨"property", by decide⟩],
    `seedbed_typescript.parser.postfix.parse_left_hand_side⟩,
   ⟨.jsx_attribute, [⟨"expression", by decide⟩],
    `seedbed_typescript.parser.jsx.parse_jsx_attribute⟩,
   ⟨.jsx_self_closing_element, [⟨"tag", by decide⟩],
    `seedbed_typescript.parser.jsx.parse_jsx_self_closing_element⟩,
   ⟨.variable_statement, [⟨"const", by decide⟩],
    `seedbed_typescript.parser.variable.parse_variable_statement⟩,
   ⟨.statement, [⟨"expression", by decide⟩, ⟨"if", by decide⟩, ⟨"variable", by decide⟩],
    `seedbed_typescript.parser.statement.parse_statement⟩,
   ⟨.file, [⟨"elements", by decide⟩], `seedbed_typescript.parser.file.parse_file⟩,
   ⟨.duplicate_jsx_attribute, [⟨"repeated_name", by decide⟩],
    `seedbed_typescript.check.check_duplicate_jsx_attribute⟩]

theorem implementations_valid :
    (implementations.all fun i => !i.choices.isEmpty) = true ∧
    (implementations.flatMap fun i => i.choices.map fun a => (i.rule, a.val)).Nodup ∧
    (implementations.map Implementation.functionName).Nodup := by decide +kernel

inductive ProofScope where
  | whole (rule : Spec.TypeScript.Rule)
  | selected (rule : Spec.TypeScript.Rule) (choices : List (Spec.TypeScript.Alternative rule))

def ProofScope.rule : ProofScope → Spec.TypeScript.Rule
  | .whole r | .selected r _ => r

def ProofScope.labels : ProofScope → List String
  | .whole r => r.alts.map Spec.TypeScript.Entry.label
  | .selected _ xs => xs.map Subtype.val

structure Obligation where
  scope : Option ProofScope
  proofName : Lean.Name
  proofModule : Lean.Name
  witnessName : Lean.Name

def obligations : List Obligation :=
  [⟨none, `seedbed_typescript.source.read_byte_spec, `Proofs.TypeScript.Source,
    `seedbed_typescript.coverage.read_byte⟩,
   ⟨some (.whole .line_terminator_sequence), `seedbed_typescript.scanner.scan_line_terminator_sequence_spec,
    `Proofs.TypeScript.Lexical.Line, `seedbed_typescript.coverage.scan_line_terminator_sequence⟩,
   ⟨some (.whole .utf8_sequence), `seedbed_typescript.scanner.utf8.scan_utf8_sequence_spec,
    `Proofs.TypeScript.Lexical.Utf8, `seedbed_typescript.coverage.scan_utf8_sequence⟩,
   ⟨some (.whole .source_character), `seedbed_typescript.scanner.utf8.scan_source_character_spec,
    `Proofs.TypeScript.Lexical.ReadCharacter, `seedbed_typescript.coverage.scan_source_character⟩,
   ⟨none, `seedbed_typescript.scanner.utf8.validate_utf8_spec,
    `Proofs.TypeScript.Lexical.Validate, `seedbed_typescript.coverage.validate_utf8⟩,
   ⟨none, `seedbed_typescript.scanner.trivia.scan_trivia_spec, `Proofs.TypeScript.Lexical.Trivia,
    `seedbed_typescript.coverage.scan_trivia⟩,
   ⟨none, `seedbed_typescript.scanner.trivia.scan_leading_spec, `Proofs.TypeScript.Lexical.Leading,
    `seedbed_typescript.coverage.scan_leading⟩,
   ⟨none, `seedbed_typescript.scanner.scan_correct, `Proofs.TypeScript.Lexical.Scan,
    `seedbed_typescript.coverage.scan_correct⟩,
   ⟨none, `seedbed_typescript.tree.Arena.arena_empty_spec, `Proofs.TypeScript.Parser.Arena,
    `seedbed_typescript.coverage.arena_empty⟩,
   ⟨none, `seedbed_typescript.tree.Arena.arena_push_spec, `Proofs.TypeScript.Parser.Arena,
    `seedbed_typescript.coverage.arena_push⟩,
   ⟨none, `seedbed_typescript.tree.Arena.arena_node_spec, `Proofs.TypeScript.Parser.Arena,
    `seedbed_typescript.coverage.arena_node⟩,
   ⟨none, `seedbed_typescript.tree.children.Children.children_of_spec,
    `Proofs.TypeScript.Tree.Children, `seedbed_typescript.coverage.children_of⟩,
   ⟨none, `seedbed_typescript.tree.children.Children.children_next_spec,
    `Proofs.TypeScript.Tree.Children, `seedbed_typescript.coverage.children_next⟩,
   ⟨none, `seedbed_typescript.tree.walk.Walk.walk_from_root_spec,
    `Proofs.TypeScript.Tree.Walk, `seedbed_typescript.coverage.walk_from_root⟩,
   ⟨none, `seedbed_typescript.tree.walk.Walk.walk_next_spec,
    `Proofs.TypeScript.Tree.Walk, `seedbed_typescript.coverage.walk_next⟩,
   ⟨none, `seedbed_typescript.trace.Trace.trace_empty_spec, `Proofs.TypeScript.Parser.Trace,
    `seedbed_typescript.coverage.trace_empty⟩,
   ⟨none, `seedbed_typescript.trace.Trace.trace_checkpoint_spec, `Proofs.TypeScript.Parser.Trace,
    `seedbed_typescript.coverage.trace_checkpoint⟩,
   ⟨none, `seedbed_typescript.trace.Trace.trace_token_spec, `Proofs.TypeScript.Parser.Trace,
    `seedbed_typescript.coverage.trace_token⟩,
   ⟨none, `seedbed_typescript.trace.Trace.trace_rewind_spec, `Proofs.TypeScript.Parser.Trace,
    `seedbed_typescript.coverage.trace_rewind⟩,
   ⟨none, `seedbed_typescript.trace.Trace.trace_push_spec, `Proofs.TypeScript.Parser.Trace,
    `seedbed_typescript.coverage.trace_push⟩,
   ⟨none, `seedbed_typescript.parser.terminal_spec, `Proofs.TypeScript.Parser.Terminal,
    `seedbed_typescript.coverage.terminal⟩,
   ⟨none, `seedbed_typescript.parser.Parser.parser_empty_spec, `Proofs.TypeScript.Parser.State,
    `seedbed_typescript.coverage.parser_empty⟩,
   ⟨none, `seedbed_typescript.parser.Parser.parser_node_spec, `Proofs.TypeScript.Parser.State,
    `seedbed_typescript.coverage.parser_node⟩,
   ⟨none, `seedbed_typescript.parser.Parser.parser_ident_spec, `Proofs.TypeScript.Parser.Identifier,
    `seedbed_typescript.coverage.parser_ident⟩,
   ⟨some (.selected .type_parameter [⟨"plain", by decide⟩]),
    `seedbed_typescript.parser.types.parse_type_parameter_spec, `Proofs.TypeScript.Parser.TypeParameter,
    `seedbed_typescript.coverage.parse_type_parameter⟩,
   ⟨none, `seedbed_typescript.parser.Parser.parser_take_spec, `Proofs.TypeScript.Parser.Take,
    `seedbed_typescript.coverage.parser_take⟩,
   ⟨some (.whole .type_parameters), `seedbed_typescript.parser.types.parse_type_parameters_spec,
    `Proofs.TypeScript.Parser.TypeParameters, `seedbed_typescript.coverage.parse_type_parameters⟩,
   ⟨none, `seedbed_typescript.token.Token.preceding_line_break_spec,
    `Proofs.TypeScript.Lexical.LineBreak, `seedbed_typescript.coverage.preceding_line_break⟩,
   ⟨none, `seedbed_typescript.parser.look_same_line_spec, `Proofs.TypeScript.Parser.Look,
    `seedbed_typescript.coverage.look_same_line⟩,
   ⟨some (.whole .type), `seedbed_typescript.parser.types.parse_type_spec,
    `Proofs.TypeScript.Parser.Types, `seedbed_typescript.coverage.parse_type⟩,
   ⟨some (.whole .type_arguments), `seedbed_typescript.parser.types.parse_type_arguments_spec,
    `Proofs.TypeScript.Parser.Types, `seedbed_typescript.coverage.parse_type_arguments⟩,
   ⟨some (.whole .annotation), `seedbed_typescript.parser.types.parse_annotation_spec,
    `Proofs.TypeScript.Parser.Annotation, `seedbed_typescript.coverage.parse_annotation⟩,
   ⟨some (.whole .parameter_list), `seedbed_typescript.parser.types.parse_parameter_list_spec,
    `Proofs.TypeScript.Parser.ParameterList, `seedbed_typescript.coverage.parse_parameter_list⟩,
   ⟨none, `seedbed_typescript.parser.cut_spec, `Proofs.TypeScript.Parser.Cut,
    `seedbed_typescript.coverage.cut⟩,
   ⟨none, `seedbed_typescript.parser.head.arrow_head_spec, `Proofs.TypeScript.Parser.ArrowHead,
    `seedbed_typescript.coverage.arrow_head⟩,
   ⟨none, `seedbed_typescript.parser.head.call_head_spec, `Proofs.TypeScript.Parser.CallHead,
    `seedbed_typescript.coverage.call_head⟩,
   ⟨none, `seedbed_typescript.parser.atom.primary_atom_spec, `Proofs.TypeScript.Parser.PrimaryAtom,
    `seedbed_typescript.coverage.primary_atom⟩,
   ⟨none, `seedbed_typescript.parser.atom.property_name_spec, `Proofs.TypeScript.Parser.PropertyName,
    `seedbed_typescript.coverage.property_name⟩,
   ⟨some (.whole .expression), `seedbed_typescript.parser.expression.parse_expression_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_expression⟩,
   ⟨some (.whole .conditional_expression),
    `seedbed_typescript.parser.expression.parse_conditional_expression_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_conditional_expression⟩,
   ⟨some (.whole .assignment_expression),
    `seedbed_typescript.parser.expression.parse_assignment_expression_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_assignment_expression⟩,
   ⟨some (.selected .concise_body [⟨"expression", by decide⟩]),
    `seedbed_typescript.parser.expression.parse_concise_body_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_concise_body⟩,
   ⟨some (.whole .arrow_function), `seedbed_typescript.parser.expression.parse_arrow_function_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_arrow_function⟩,
   ⟨some (.whole .shift), `seedbed_typescript.parser.binary.parse_shift_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_shift⟩,
   ⟨some (.whole .multiplicative), `seedbed_typescript.parser.binary.parse_multiplicative_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_multiplicative⟩,
   ⟨some (.whole .primary_expression),
    `seedbed_typescript.parser.postfix.parse_primary_expression_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_primary_expression⟩,
   ⟨some (.whole .left_hand_side), `seedbed_typescript.parser.postfix.parse_left_hand_side_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_left_hand_side⟩,
   ⟨some (.whole .jsx_attribute), `seedbed_typescript.parser.jsx.parse_jsx_attribute_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_jsx_attribute⟩,
   ⟨some (.whole .jsx_self_closing_element),
    `seedbed_typescript.parser.jsx.parse_jsx_self_closing_element_spec,
    `Proofs.TypeScript.Parser.Expressions, `seedbed_typescript.coverage.parse_jsx_self_closing_element⟩,
   ⟨some (.whole .variable_statement),
    `seedbed_typescript.parser.«variable».parse_variable_statement_spec,
    `Proofs.TypeScript.Parser.Variable, `seedbed_typescript.coverage.parse_variable_statement⟩,
   ⟨some (.whole .statement), `seedbed_typescript.parser.statement.parse_statement_spec,
    `Proofs.TypeScript.Parser.Statement, `seedbed_typescript.coverage.parse_statement⟩,
   ⟨some (.whole .file), `seedbed_typescript.parser.file.parse_file_spec,
    `Proofs.TypeScript.Parser.File, `seedbed_typescript.coverage.parse_file⟩,
   ⟨none, `seedbed_typescript.parser.file.end_of_file_spec,
    `Proofs.TypeScript.Parser.EndOfFile, `seedbed_typescript.coverage.end_of_file⟩,
   ⟨none, `seedbed_typescript.parser.file.run_file_spec,
    `Proofs.TypeScript.Parser.Whole, `seedbed_typescript.coverage.run_file⟩,
   ⟨none, `seedbed_typescript.parser.file.parse_spec,
    `Proofs.TypeScript.Parser.Parse, `seedbed_typescript.coverage.parse⟩,
   ⟨none, `seedbed_typescript.parser.file.trace_rebuilds_source,
    `Proofs.TypeScript.Parser.Parse, `seedbed_typescript.coverage.trace_rebuilds_source⟩,
   ⟨none, `seedbed_typescript.parser.file.malformed_utf8,
    `Proofs.TypeScript.Parser.Encoding, `seedbed_typescript.coverage.malformed_utf8⟩,
   ⟨none, `seedbed_typescript.parser.file.parse_total,
    `Proofs.TypeScript.Parser.ParseCorrect, `seedbed_typescript.coverage.parse_total⟩,
   ⟨none, `seedbed_typescript.parser.file.parse_file_limits,
    `Proofs.TypeScript.Parser.ParseCorrect, `seedbed_typescript.coverage.parse_file_limits⟩,
   ⟨none, `seedbed_typescript.parser.file.parse_file_correct,
    `Proofs.TypeScript.Parser.ParseCorrect, `seedbed_typescript.coverage.parse_file_correct⟩,
   ⟨some (.whole .duplicate_jsx_attribute), `seedbed_typescript.check.check_duplicate_jsx_attribute_spec,
    `Proofs.TypeScript.Check.Attributes, `seedbed_typescript.coverage.check_duplicate_jsx_attribute⟩,
   ⟨none, `seedbed_typescript.check.check_correct,
    `Proofs.TypeScript.Check.Correct, `seedbed_typescript.coverage.check_correct⟩,
   ⟨none, `seedbed_typescript.check.check_same_meaning,
    `Proofs.TypeScript.Check.Visibility, `seedbed_typescript.coverage.check_same_meaning⟩,
   ⟨none, `seedbed_typescript.checked.parse_checked_ok_iff,
    `Proofs.TypeScript.Check.Preservation, `seedbed_typescript.coverage.parse_checked_ok_iff⟩,
   ⟨none, `seedbed_typescript.checked.parse_checked_correct,
    `Proofs.TypeScript.Check.Checked, `seedbed_typescript.coverage.parse_checked_correct⟩,
   ⟨none, `seedbed_typescript.checked.parse_checked_total,
    `Proofs.TypeScript.Check.Total, `seedbed_typescript.coverage.parse_checked_total⟩]

theorem obligations_unique :
    (obligations.map Obligation.proofName).Nodup ∧
    (obligations.map Obligation.witnessName).Nodup ∧
    ((obligations.filterMap Obligation.scope).map ProofScope.rule).Nodup ∧
    ((obligations.filterMap Obligation.scope).all fun s =>
      !s.labels.isEmpty && s.labels.Nodup) = true := by decide +kernel

end Proofs.TypeScript
