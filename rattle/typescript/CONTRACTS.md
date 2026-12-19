# TypeScript library contracts

Regenerate with `node coverage.mjs --write` after reviewing contract changes.
This inventory counts explicit `#[total]` and `ensures` annotations in production functions.
Bazel checks the corresponding AnTT obligations. Some postconditions only constrain bounds.
See the [proof scope](README.md#proof-scope) for what the contracts establish.

| Library functions | Count |
| --- | ---: |
| Total with postcondition | 68 |
| Total only | 2 |
| Postcondition only | 5 |
| Neither | 90 |
| All | 165 |

## [src/ascii.rt](src/ascii.rt)

**Total with postcondition** — `byte_at`, `is_start`, `is_part`, `is_space`, `scan_part`, `scan_digits`, `scan_space`, `newline`

## [src/check.rt](src/check.rt)

**Total with postcondition** — `binary_operator`, `binary`, `spans`, `check`

**Postcondition only** — `parse_checked`

## [src/kind.rt](src/kind.rt)

**Total with postcondition** — `keyword`

## [src/lexer.rt](src/lexer.rt)

**Total with postcondition** — `new`, `bad`, `line`, `space`, `comment`, `marker`, `conflict`, `scan`, `tokenize`

## [src/literal.rt](src/literal.rt)

**Total with postcondition** — `flag`, `digit`, `digits`, `prefixed`, `number`, `quoted`

**Total only** — `escape`

## [src/name.rt](src/name.rt)

**Total with postcondition** — `decode`, `contains`, `escaped`, `word`, `name`

**Total only** — `allowed`

## [src/parser.rt](src/parser.rt)

**Total with postcondition** — `is_name`, `single_line`, `significant`, `insert_semicolon`, `save`, `restore`, `mark`, `finish`, `kind`, `at`, `nth`, `reset`, `bump`, `eat`, `fail`, `expect`, `semi`, `emit`, `leaf`, `take`, `ident`, `enter`, `rescan_template`

**Postcondition only** — `leave`, `split_less`, `file`, `parse`

## [src/parser/context.rt](src/parser/context.rt)

**Total with postcondition** — `suffix`, `attribute_end`

**Neither** — `attribute_string`, `parse_regex`, `template_token`, `parse_template`, `jsx_ident`, `tag_name`, `jsx_expression`, `attributes`, `children`, `parse_jsx`

## [src/parser/declaration.rt](src/parser/declaration.rt)

**Total with postcondition** — `accessor`, `method_kind`, `literal_property`

**Neither** — `parse_declaration`, `type_declaration`, `enumeration`, `module`, `decorator`, `modifier`, `parse_modifiers`, `parse_property_name`, `initializer`, `parse_binding`, `parse_parameter`, `parse_parameters`, `parse_function`, `parse_method`, `heritage`, `parse_class`, `class_member`

## [src/parser/expression.rt](src/parser/expression.rt)

**Total with postcondition** — `rescan_greater`

**Neither** — `parse_sequence`, `parse_expr`, `contextual_operand`, `arrow_start`, `arrow_signature`, `parse_arrow`, `parse_binary`, `parse_unary`, `parse_left`, `parse_heritage`, `type_args`, `follows_instantiation`, `parse_chain`, `grouped`, `items`, `parse_property`, `parse_primary`

## [src/parser/greater.rt](src/parser/greater.rt)

**Total with postcondition** — `greater`

## [src/parser/operators.rt](src/parser/operators.rt)

**Total with postcondition** — `precedence`, `next_min`, `continues`

## [src/parser/statement.rt](src/parser/statement.rt)

**Total with postcondition** — `module_name`

**Neither** — `parse_statement`, `starts_declaration`, `parse_block`, `starts_variables`, `parse_variables`, `parse_variable`, `condition`, `parse_control`, `parse_for`, `parse_switch`, `parse_try`, `parse_jump`, `type_specifier`, `parse_specifiers`, `parse_module_source`, `parse_alias`, `import_phase`, `parse_import`, `parse_export`

## [src/parser/types.rt](src/parser/types.rt)

**Neither** — `parse_annotation`, `parse_return_annotation`, `parse_return_type`, `parse_type_parameters`, `parse_type_arguments`, `starts_signature`, `function_type`, `parameter_tail`, `parse_type`, `type_expression`, `parse_operand`, `starts_type`, `parse_base`, `parse_jsdoc_function`, `parse_reference`, `parse_attributes`, `parse_template_type`, `parse_tuple`, `parse_tuple_type`, `mapped`, `parse_mapped`, `parse_type_body`, `parse_members`, `is_index_signature`, `parse_index_signature`, `parse_member`, `member_end`

## [src/punctuation.rt](src/punctuation.rt)

**Total with postcondition** — `punctuation`
