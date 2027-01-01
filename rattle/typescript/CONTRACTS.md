# TypeScript library contracts

Regenerate with `node coverage.mjs --write` after reviewing contract changes.
This inventory counts explicit `#[total]` and `ensures` annotations in production functions.
The check also pins selected public postconditions in [rules.mjs](rules.mjs) and rejects new entry preconditions.
Bazel checks the corresponding AnTT obligations. Some postconditions only constrain bounds.
See the [proof scope](README.md#proof-scope) for what the contracts establish.

| Library functions | Count |
| --- | ---: |
| Total with postcondition | 365 |
| Total only | 0 |
| Postcondition only | 0 |
| Neither | 0 |
| All | 365 |

## Grammar obligations

[rules.tsv](rules.tsv) tracks mutually recursive parser functions and free parser functions
returning `Step` alone or alongside a parser. Each scope describes the local contract.
The check validates names and contract references. It cannot establish semantic completeness.
These counts exclude unimplemented language productions. See the [definitions](README.md#grammar-obligations).

| Scope | Functions |
| --- | ---: |
| terminal | 12 |
| composition | 116 |
| success | 0 |
| dispatch | 0 |
| pending | 0 |
| All | 128 |

## TypeScript compiler inventory

The [compiler map](compiler-rules.tsv) starts at TypeScript 5.9.3’s `parseSourceFileWorker`.
It follows references to functions in the parser closure, including callbacks, and selects
names starting with `parse`, `tryParse`, `reparse` or `tryReparse`. The nested comment parser
and separate JSON entry point are outside this inventory.

| Status | Functions | Meaning |
| --- | ---: | --- |
| Mapped | 213 | Corresponding Rattle production identified |
| Partial | 15 | Known limitation listed alongside the production |
| Support | 17 | Shared operation or repeated parsing pattern |
| Pending | 0 | No matching production |
| All | 245 | Reachable names in the selected families |

The check enforces complete bookkeeping and validates production names. A mapping gives
no guarantee of compiler equivalence. See [grammar obligations](README.md#grammar-obligations)
for the AnTT statements and [known differences](README.md#known-differences) for counterexamples.

## Production evidence

The compiler graph has 405 reachable parser helpers across all name families.
It includes 2384 reference sites and 1781 distinct directed pairs.
Of the sites, 2247 call the helper directly. Other references include callbacks.

[CompilerEvidence](specs/CompilerEvidence.antt) requires a two-way theorem between a recursive run
and a production using compiler-derived predicates. It also checks that the implementation contract
implies the production. The [inventory check](rules.mjs) pins the production, arguments, depth limit,
preconditions and predicate declarations. Run the Rattle build to check the proofs.

For `parseNonArrayType`, [base-selection](proofs/Arguments.antt) combines the generated
postconditions of `parse_base` at the current source mark. [BaseResult](specs/BaseResult.antt)
proves uniqueness, stability for ordinary results and termination at sufficient depth.

| Evidence | Helpers |
| --- | ---: |
| Local theorem and contract | 34 |
| Local theorem and every reachable dependency listed | 0 |
| No local theorem in this inventory | 371 |

| Compiler function | Rattle function | Production | Shortest path to missing evidence |
| --- | --- | --- | --- |
| `parseType` | `parse_type` | [ConditionalAgreement](specs/ConditionalAgreement.antt) | `parseType` → `allowConditionalTypesAnd` |
| `parseTypeAnnotation` | `parse_annotation` | [AnnotationProduction](specs/AnnotationProduction.antt) | `parseTypeAnnotation` → `parseOptional` |
| `parseInitializer` | `initializer` | [InitializerProduction](specs/InitializerProduction.antt) | `parseInitializer` → `parseAssignmentExpressionOrHigher` |
| `parseVariableDeclaration` | `parse_variable` | [VariableProduction](specs/VariableProduction.antt) | `parseVariableDeclaration` → `finishNode` |
| `parseVariableDeclarationList` | `parse_variables` | [VariableListProduction](specs/VariableListProduction.antt) | `parseVariableDeclarationList` → `canFollowContextualOfKeyword` |
| `parseVariableStatement` | `parse_statement`, `parse_declaration` | [VariableBoundary](specs/VariableBoundary.antt) | `parseVariableStatement` → `finishNode` |
| `parseTypeParameter` | `type_parameter_head`, `type_parameter_tail`, `expression_constraint`, `parse_type_parameters` | [GenericParameter](specs/GenericParameter.antt) | `parseTypeParameter` → `finishNode` |
| `parseTypeParameters` | `parse_type_parameters` | [GenericProduction](specs/GenericProduction.antt) | `parseTypeParameters` → `parseBracketedList` |
| `parseTypeArgumentsOfTypeReference` | `parse_reference`, `parse_type_arguments` | [ReferenceSite](specs/ReferenceSite.antt) | `parseTypeArgumentsOfTypeReference` → `parseBracketedList` |
| `parseTypeReference` | `parse_reference` | [ReferenceBranch](specs/ReferenceBranch.antt) | `parseTypeReference` → `finishNode` |
| `parseTypeQuery` | `parse_reference` | [ReferenceBranch](specs/ReferenceBranch.antt) | `parseTypeQuery` → `finishNode` |
| `parseImportType` | `parse_reference`, `parse_attributes`, `parse_attribute_list` | [ReferenceBranch](specs/ReferenceBranch.antt) | `parseImportType` → `finishNode` |
| `parseUnionTypeOrHigher` | `parse_union` | [SeriesResult](specs/SeriesResult.antt) | `parseUnionTypeOrHigher` → `parseUnionOrIntersectionType` → `createNodeArray` |
| `parseIntersectionTypeOrHigher` | `parse_intersection` | [SeriesResult](specs/SeriesResult.antt) | `parseIntersectionTypeOrHigher` → `parseTypeOperatorOrHigher` → `allowConditionalTypesAnd` |
| `parseUnionOrIntersectionType` | `parse_union`, `parse_intersection`, `parse_constituent` | [SeriesResult](specs/SeriesResult.antt) | `parseUnionOrIntersectionType` → `createNodeArray` |
| `parseTypeOperatorOrHigher` | `parse_operand` | [OperandProduction](specs/OperandProduction.antt) | `parseTypeOperatorOrHigher` → `allowConditionalTypesAnd` |
| `parseTypeOperator` | `parse_operand` | [OperatorBranch](specs/OperatorBranch.antt) | `parseTypeOperator` → `finishNode` |
| `parsePostfixTypeOrHigher` | `parse_operand`, `parse_index_type` | [PostfixProduction](specs/PostfixProduction.antt) | `parsePostfixTypeOrHigher` → `finishNode` |
| `parseInferType` | `parse_operand`, `parse_infer` | [InferProduction](specs/InferProduction.antt) | `parseInferType` → `finishNode` |
| `parseTypeParameterOfInferType` | `parse_infer`, `entity_head`, `infer_bound` | [InferSite](specs/InferSite.antt) | `parseTypeParameterOfInferType` → `finishNode` |
| `parseNonArrayType` | `parse_base` | [BaseProduction](specs/BaseProduction.antt) | `parseNonArrayType` → `isStartOfMappedType` |
| `parseLiteralTypeNode` | `parse_base` | [AtomBranch](specs/AtomBranch.antt) | `parseLiteralTypeNode` → `finishNode` |
| `parseParenthesizedType` | `parse_base` | [AtomBranch](specs/AtomBranch.antt) | `parseParenthesizedType` → `finishNode` |
| `parseJSDocAllType` | `parse_base` | [AtomBranch](specs/AtomBranch.antt) | `parseJSDocAllType` → `finishNode` |
| `parseJSDocUnknownOrNullableType` | `parse_base` | [AtomBranch](specs/AtomBranch.antt) | `parseJSDocUnknownOrNullableType` → `finishNode` |
| `parseJSDocNonNullableType` | `parse_base` | [AtomBranch](specs/AtomBranch.antt) | `parseJSDocNonNullableType` → `finishNode` |
| `parseAssertsTypePredicate` | `parse_assertion` | [AssertionProduction](specs/AssertionProduction.antt) | `parseAssertsTypePredicate` → `finishNode` |
| `parseThisTypeNode` | `parse_base`, `parse_assertion` | [ReceiverSite](specs/ReceiverSite.antt) | `parseThisTypeNode` → `finishNode` |
| `parseThisTypePredicate` | `parse_base` | [ReceiverSite](specs/ReceiverSite.antt) | `parseThisTypePredicate` → `finishNode` |
| `parseKeywordAndNoDot` | `parse_base` | [NamedSite](specs/NamedSite.antt) | `parseKeywordAndNoDot` → `parseTokenNode` |
| `parseTupleType` | `parse_tuple` | [TupleProduction](specs/TupleProduction.antt) | `parseTupleType` → `finishNode` |
| `parseTupleElementNameOrTupleElementType` | `parse_tuple_member` | [TupleMember](specs/TupleMember.antt) | `parseTupleElementNameOrTupleElementType` → `finishNode` |
| `parseTupleElementType` | `parse_tuple_type` | [TupleElement](specs/TupleElement.antt) | `parseTupleElementType` → `finishNode` |
| `parseTemplateType` | `parse_template_type` | [TypeTemplateProduction](specs/TypeTemplateProduction.antt) | `parseTemplateType` → `finishNode` |

The dependency check includes cycles, recovery and shared helpers. It counts only the typed
links above. A gap can include a separate proof with a different signature. Static references
alone cannot establish equivalence to TypeScript. The file entry currently has this path to a gap
in the inventory — `parseSourceFileWorker`.

## Terminal helper proofs

[TerminalEvidence](specs/TerminalEvidence.antt), [TokenEvidence](specs/TokenEvidence.antt) and [SiteEvidence](specs/SiteEvidence.antt) cover 55 reachable helpers.
The second compares contracts with [token tests](specs/CompilerTokens.antt) read from the compiler.
The table states the result proved for each helper. The production counts above exclude these
separate results. Token spans use significant bytes. Node flags, trivia ownership and compiler
error recovery are outside this comparison. Lookahead uses the supplied context flags.
Node flags and trivia ownership remain outside the finishNode result.

| Compiler helper | Rattle entry | Verified behavior |
| --- | --- | --- |
| `token` | `Parser.kind` | current token kind and scanner range at a valid cursor |
| `parseTokenNode` | `Parser.leaf` | leaf kind, span and following token kind |
| `parseOptionalToken` | `Parser.take` | matched leaf or unchanged parser |
| `parseOptional` | `Parser.eat` | unique parser and Boolean result with no leaf |
| `canParseSemicolon` | `Parser.semi` | success exactly when explicit or insertable |
| `tryParseSemicolon` | `Parser.semi` | success and cursor change before diagnostic recovery |
| `parseSemicolon` | `Parser.semi` | unique result including the first error |
| `reScanLessThanToken` | `Parser.split_less` | new token kind and end at a valid cursor |
| `isStartOfMappedType` | `mapped`, `mapped_key` | unique decision with signed readonly and contextual key |
| `isIdentifier2` | `context_name` | identifier decision on scanner tokens under supplied context flags |
| `nextTokenIsIdentifierOrKeywordOnSameLine` | `peek_same_line` | same-line test after one scan |
| `isBindingIdentifier` | `binding_name` | decision on scanner tokens |
| `isLiteralPropertyName` | `accessor` | property names after an accessor word |
| `canFollowModifier` | `modifier_target` | decision on every token kind |
| `canFollowExportModifier` | `export_target` | decision on every token kind |
| `canFollowGetOrSetKeyword` | `accessor` | choice of getter or setter |
| `canParseModuleExportName` | `module_name_kind` | decision on scanner tokens |
| `isImportAttributeName2` | `attribute_name` | success exactly on this token set |
| `isBindingIdentifierOrPrivateIdentifierOrPattern` | `variable_start` | decision on scanner tokens |
| `isHeritageClause2` | `base_end` | heritage keywords among the tokens ending a base list |
| `nextTokenIsOpenParenOrLessThanOrDot` | `import_follower` | decision on the token after import |
| `isBinaryOperator2` | `precedence` | positive precedence under the supplied in flag |
| `nextTokenCanFollowDefaultKeyword` | `default_modifier` | decision on two tokens and a line break |
| `nextTokenIsClassKeywordOnSameLine` | `default_modifier` | decision after abstract |
| `nextTokenIsFunctionKeywordOnSameLine` | `default_modifier` | decision after async |
| `nextTokenCanFollowExportModifier` | `modifier` | decision after export type |
| `nextTokenCanFollowModifier` | `modifier` | decision at any modifier keyword |
| `nextTokenIsOnSameLineAndCanFollowModifier` | `modifier` | decision at modifiers bound to their line |
| `isUnambiguouslyIndexSignature` | `is_index_signature` | decision after an opening bracket |
| `isIndexSignature` | `is_index_signature` | decision on four tokens |
| `isTupleElementName` | `tuple_label` | decision on four tokens |
| `isNextTokenColonOrQuestionColon` | `tuple_label` | decision after a name without dots |
| `isValidHeritageClauseObjectLiteral` | `base_start` | decision at an opening brace |
| `isStartOfLeftHandSideExpression` | `base_start` | decision except at a brace or implements |
| `isStartOfExpression` | `item_start` | argument start apart from a spread |
| `canFollowTypeArgumentsInExpression` | `follows_instantiation` | decision unless the angle was split from a longer operator |
| `nextTokenIsNumericOrBigIntLiteral` | `starts_argument` | decision after a minus sign |
| `nextTokenIsOpenParenOrLessThan` | `starts_signature` | decision after new in a type member |
| `nextTokenIsEqualsOrSemicolonOrColonToken` | `starts_resource` | decision after of in a plain for header |
| `nextTokenIsIdentifierOrKeyword` | `class_name` | negated decision after implements |
| `isImplementsClause` | `class_name` | negated decision at implements |
| `canFollowContextualOfKeyword` | `missing_list` | decision at of |
| `nextTokenIsIdentifier` | `missing_list` | decision after of when one token and a closing parenthesis follow |
| `nextTokenIsStringLiteral` | `import_phase` | negated decision after defer from |
| `nextTokenIsFromKeywordOrEqualsToken` | `import_phase` | decision after type from |
| `tokenAfterImportDefinitelyProducesImportDeclaration` | `import_phase` | decision after type, together with a name |
| `nextTokenIsOpenBrace` | `modifier_in` | rejection of static before a block |
| `nextTokenIsIdentifierOnSameLine` | `declaration_step` | decision after interface, type or defer |
| `nextTokenIsIdentifierOrStringLiteralOnSameLine` | `declaration_step` | decision after module or namespace |
| `nextTokenIsIdentifierOrKeywordOrLiteralOnSameLine` | `contextual_operand` | decision outside an await reparse |
| `getNodePos` | `Parser.mark` | scan from the end offset to the first significant byte at a valid cursor |
| `finishNode` | `Parser.finish` | kind, children and end position at a valid cursor |
| `inYieldContext` | `context_name` | yield case of the shared ContextName rule |
| `inAwaitContext` | `context_name` | await case of the shared ContextName rule |
| `inDisallowInContext` | `item_start` | effect on in at the start of an argument |

## Compiler list calls

The [extractor](compiler.mjs) finds 30 direct calls in 23 contexts. It checks that ordinary
lists test the terminator first. Delimited lists test the item first and continue on a comma.
Bracketed lists forward to the delimited helper. Bracket numbers below are opening and
closing token kinds. The semicolon option affects recovery after a missing comma.

[CompilerLists](specs/CompilerLists.antt) specifies all 26 termination tests.
JSX children and JSDoc comments have dedicated loops. RestProperties has no direct call.
The final column names the [AnTT comparison](specs/ListAgreement.antt) of the stop
condition with the local grammar. Source and heritage use one-way implications.
Variable and generic lists require a failed start test. The type argument comparison
applies after an item. These results leave item parsing and recovery as separate obligations.

| Context | Caller | Helper and options | Item | Local productions | Stop proof |
| --- | --- | --- | --- | --- | --- |
| SourceElements | parseSourceFileWorker | parseList | `parseStatement` | `file`, `pass`, `preview`, `prepare`, `reparse` | `source` |
| TypeArguments | parseTypeArgumentsOfTypeReference | parseBracketedList 30/32 | `parseType` | `parse_reference`, `parse_type_arguments` | `after-type` |
| TypeParameters | parseTypeParameters | parseBracketedList 30/32 | `parseTypeParameter` | `parse_type_parameters` | `generics` |
| JSDocParameters | parseParametersWorker | parseDelimitedList | `parseJSDocParameter` | `parse_jsdoc_function` | `documentation` |
| Parameters | parseParametersWorker | parseDelimitedList | `() => allowAmbiguity ? parseParameter(savedAwaitContext) : parseParameterForSpeculation(savedAwaitContext)` | `parse_parameters` | `parameters` |
| Parameters | parseIndexSignatureDeclaration | parseBracketedList 23/24 | `() => parseParameter(false)` | `parse_index_signature` | `parameters` |
| TypeMembers | parseObjectTypeMembers | parseList | `parseTypeMember` | `parse_type_body`, `parse_members` | `members` |
| TypeMembers | parseMappedType | parseList | `parseTypeMember` | `parse_mapped` | `members` |
| TupleElementTypes | parseTupleType | parseBracketedList 23/24 | `parseTupleElementNameOrTupleElementType` | `parse_tuple` | `tuple` |
| JsxAttributes | parseJsxAttributes | parseList | `parseJsxAttribute` | `attributes` | `attributes` |
| ArgumentExpressions | parseArgumentList | parseDelimitedList | `parseArgumentExpression` | `items` | `arguments` |
| TypeArguments | parseTypeArgumentsInExpression | parseDelimitedList | `parseType` | `type_args` | `after-type` |
| ArrayLiteralMembers | parseArrayLiteralExpression | parseDelimitedList | `parseArgumentOrArrayLiteralElement` | `parse_primary`, `items` | `array` |
| ObjectLiteralMembers | parseObjectLiteralExpression | parseDelimitedList semicolon recovery | `parseObjectLiteralElement` | `parse_primary`, `items` | `properties` |
| BlockStatements | parseBlock | parseList | `parseStatement` | `parse_block` | `block` |
| SwitchClauseStatements | parseCaseClause | parseList | `parseStatement` | `parse_switch` | `statements` |
| SwitchClauseStatements | parseDefaultClause | parseList | `parseStatement` | `parse_switch` | `statements` |
| SwitchClauses | parseCaseBlock | parseList | `parseCaseOrDefaultClause` | `parse_switch` | `clauses` |
| ObjectBindingElements | parseObjectBindingPattern | parseDelimitedList | `parseObjectBindingElement` | `parse_binding` | `object-pattern` |
| ArrayBindingElements | parseArrayBindingPattern | parseDelimitedList | `parseArrayBindingElement` | `parse_binding` | `array-pattern` |
| VariableDeclarations | parseVariableDeclarationList | parseDelimitedList | `inForStatementInitializer ? parseVariableDeclaration : parseVariableDeclarationAllowExclamation` | `parse_variables` | `variables-end` |
| HeritageClauses | parseHeritageClauses | parseList | `parseHeritageClause` | `heritage` | `heritage` |
| HeritageClauseElement | parseHeritageClause | parseDelimitedList | `parseExpressionWithTypeArguments` | `heritage` | `bases` |
| TypeArguments | tryParseTypeArguments | parseBracketedList 30/32 | `parseType` | `parse_type_arguments` | `after-type` |
| ClassMembers | parseClassMembers | parseList | `parseClassElement` | `parse_class` | `class` |
| EnumMembers | parseEnumDeclaration | parseDelimitedList | `parseEnumMember` | `enumeration` | `enumeration` |
| BlockStatements | parseModuleBlock | parseList | `parseStatement` | `module` | `block` |
| ImportAttributes | parseImportAttributes | parseDelimitedList semicolon recovery | `parseImportAttribute` | `parse_attribute_list` | `options` |
| ImportOrExportSpecifiers | parseNamedImportsOrExports | parseBracketedList 19/20 | `parseImportSpecifier` | `parse_specifiers` | `specifiers` |
| ImportOrExportSpecifiers | parseNamedImportsOrExports | parseBracketedList 19/20 | `parseExportSpecifier` | `parse_specifiers` | `specifiers` |

## Agreement of recursive calls

These counts classify the contracts for [linked goals](specs/Goals.antt) in
[the induction](specs/Induction.antt). An induction step can still depend on
agreement for its children. The inventory reads declarations only. AnTT checks
the proof terms. The two sequence modes count as one constructor.

| Contract | Count |
| --- | ---: |
| Induction step | 54 |
| Agreement still required | 0 |
| Trivial conclusion | 0 |
| All | 54 |

**Induction step** — `probe`, `doc-value`, `doc-parameter`, `arrow-signature`, `arrow-probe`, `type-parameters`, `type-arguments`, `parameter`, `parameters`, `annotation`, `typed`, `constraint-body`, `jsx-element`, `template`, `seq`, `arrow`, `precedence`, `rejected-infix`, `unary-in`, `chain`, `decoration`, `modifiers`, `summary`, `declaration`, `import-statement`, `export-statement`, `namespace-body`, `class`, `decorated-class`, `destructure`, `binding-variable`, `variable-statement`, `variables`, `initialize`, `property-name`, `field`, `class-member`, `method`, `function`, `property`, `operand-in`, `expression`, `condition`, `iteration`, `jump`, `selection`, `cases`, `clause`, `handler`, `control`, `required`, `statement`, `prefix`, `block`

**Agreement still required** — None

**Trivial conclusion** — None

## Sufficient depth for grammar calls

The [budget theorem](specs/ProductionBudget.antt) constructs a stable result for each
complete call from its stated entry conditions. Intermediate prefixes retain a given
ordinary derivation at larger limits. This inventory counts theorem cases. It separates
the two sequence modes, two annotation modes and four destructuring modes. Binary
success and failure are two cases of the same evaluation.

| Case | Count |
| --- | ---: |
| Stable answer | 53 |
| Prefix replay | 6 |

**Prefix cases** — `seq false`, `destructure g.items`, `destructure (g.selected array)`, `cases`, `clause`, `prefix`

## Replay at larger depth budgets

Each public [Lift](specs/Replay.antt) declaration below concerns one ordinary result
and its child calls. The inventory reads signatures in registered replay modules.
AnTT checks each proof. The counts do not establish replay of an entire file.

| Local step | Proof |
| --- | --- |
| `seq` | [ExpressionReplay.lift](specs/ExpressionReplay.antt) |
| `template` | [TemplateReplay.lift](specs/TemplateReplay.antt) |
| `type-arguments` | [ArgumentReplay.list](specs/ArgumentReplay.antt) |
| `probe` | [ArgumentReplay.speculate](specs/ArgumentReplay.antt) |
| `annotation` | [AnnotationReplay.lift](specs/AnnotationReplay.antt) |
| `doc-value` | [DocReplay.value](specs/DocReplay.antt) |
| `doc-parameter` | [DocReplay.parameter](specs/DocReplay.antt) |
| `chain` | [ChainReplay.lift](specs/ChainReplay.antt) |
| `unary-in` | [UnaryReplay.lift](specs/UnaryReplay.antt) |
| `precedence` | [BinaryReplay.accepted](specs/BinaryReplay.antt) |
| `rejected-infix` | [BinaryReplay.rejected](specs/BinaryReplay.antt) |
| `decoration` | [ModifierReplay.decorate](specs/ModifierReplay.antt) |
| `modifiers` | [ModifierReplay.lift](specs/ModifierReplay.antt) |
| `summary` | [ModifierReplay.flags](specs/ModifierReplay.antt) |
| `initialize` | [PropertyReplay.init](specs/PropertyReplay.antt) |
| `property-name` | [PropertyReplay.name](specs/PropertyReplay.antt) |
| `destructure` | [BindingReplay.lift](specs/BindingReplay.antt) |
| `parameter` | [ParameterReplay.lift](specs/ParameterReplay.antt) |
| `parameters` | [ParameterListReplay.lift](specs/ParameterListReplay.antt) |
| `type-parameters` | [GenericReplay.lift](specs/GenericReplay.antt) |
| `arrow-signature` | [ArrowReplay.header](specs/ArrowReplay.antt) |
| `arrow-probe` | [ArrowReplay.look](specs/ArrowReplay.antt) |
| `binding-variable` | [VariableReplay.single](specs/VariableReplay.antt) |
| `variables` | [VariableReplay.lift](specs/VariableReplay.antt) |
| `jump` | [JumpReplay.transfer](specs/JumpReplay.antt) |
| `variable-statement` | [JumpReplay.declaration](specs/JumpReplay.antt) |
| `condition` | [ConditionReplay.lift](specs/ConditionReplay.antt) |
| `expression` | [StatementReplay.evaluate](specs/StatementReplay.antt) |
| `required` | [StatementReplay.require](specs/StatementReplay.antt) |
| `prefix` | [StatementReplay.before](specs/StatementReplay.antt) |
| `block` | [StatementReplay.group](specs/StatementReplay.antt) |
| `statement` | [StatementReplay.lift](specs/StatementReplay.antt) |
| `control` | [FlowReplay.flow](specs/FlowReplay.antt) |
| `handler` | [FlowReplay.handle](specs/FlowReplay.antt) |
| `iteration` | [FlowReplay.iterate](specs/FlowReplay.antt) |
| `cases` | [FlowReplay.labels](specs/FlowReplay.antt) |
| `clause` | [FlowReplay.contents](specs/FlowReplay.antt) |
| `selection` | [FlowReplay.select](specs/FlowReplay.antt) |
| `operand-in` | [AssignmentReplay.value](specs/AssignmentReplay.antt) |
| `arrow` | [AssignmentReplay.body](specs/AssignmentReplay.antt) |
| `namespace-body` | [NamespaceReplay.lift](specs/NamespaceReplay.antt) |
| `method` | [MethodReplay.lift](specs/MethodReplay.antt) |
| `function` | [MethodReplay.routine](specs/MethodReplay.antt) |
| `property` | [ObjectReplay.lift](specs/ObjectReplay.antt) |
| `decorated-class` | [ElementReplay.expression](specs/ElementReplay.antt) |
| `field` | [ElementReplay.lift](specs/ElementReplay.antt) |
| `class-member` | [MemberReplay.lift](specs/MemberReplay.antt) |
| `class` | [ClassReplay.lift](specs/ClassReplay.antt) |
| `import-statement` | [ModuleReplay.load](specs/ModuleReplay.antt) |
| `export-statement` | [ModuleReplay.publish](specs/ModuleReplay.antt) |
| `declaration` | [DispatchReplay.lift](specs/DispatchReplay.antt) |
| `jsx-element` | [JsxReplay.lift](specs/JsxReplay.antt) |
| `typed` | [UnionReplay.lift](specs/UnionReplay.antt) |
| `constraint-body` | [UnionReplay.constraint](specs/UnionReplay.antt) |

**Declared** 54 of 54

**Pending** None

## Raw syntax tree construction

A [growth step](specs/GrowthAt.antt) assumes the child steps for the same derivation.
Only successful calls require a forest. Error-only goals are listed separately.
This is an inventory of signatures. The proof for the complete file is separate.

| Local step | Proof |
| --- | --- |
| `seq` | [SequenceGrowth.sequence](specs/SequenceGrowth.antt) |
| `precedence` | [BinaryGrowth.binary](specs/BinaryGrowth.antt) |
| `arrow` | [AssignmentGrowth.tail](specs/AssignmentGrowth.antt) |
| `operand-in` | [AssignmentGrowth.assignment](specs/AssignmentGrowth.antt) |
| `condition` | [StatementGrowth.test](specs/StatementGrowth.antt) |
| `expression` | [StatementGrowth.evaluate](specs/StatementGrowth.antt) |
| `required` | [StatementGrowth.nested](specs/StatementGrowth.antt) |
| `prefix` | [StatementGrowth.statements](specs/StatementGrowth.antt) |
| `block` | [StatementGrowth.braces](specs/StatementGrowth.antt) |
| `control` | [FlowGrowth.flow](specs/FlowGrowth.antt) |
| `handler` | [FlowGrowth.exception](specs/FlowGrowth.antt) |
| `cases` | [SwitchGrowth.list](specs/SwitchGrowth.antt) |
| `clause` | [SwitchGrowth.branch](specs/SwitchGrowth.antt) |
| `selection` | [SwitchGrowth.switch](specs/SwitchGrowth.antt) |
| `iteration` | [LoopGrowth.loop](specs/LoopGrowth.antt) |
| `jump` | [JumpGrowth.transfer](specs/JumpGrowth.antt) |
| `variable-statement` | [JumpGrowth.declaration](specs/JumpGrowth.antt) |
| `statement` | [DispatchGrowth.dispatch](specs/DispatchGrowth.antt) |
| `jsx-element` | [JsxGrowth.element](specs/JsxGrowth.antt) |
| `type-arguments` | [ProbeGrowth.arguments](specs/ProbeGrowth.antt) |
| `probe` | [ProbeGrowth.angles](specs/ProbeGrowth.antt) |
| `arrow-signature` | [ProbeGrowth.signature](specs/ProbeGrowth.antt) |
| `arrow-probe` | [ProbeGrowth.arrow](specs/ProbeGrowth.antt) |
| `chain` | [ChainGrowth.member](specs/ChainGrowth.antt) |
| `unary-in` | [UnaryGrowth.unary](specs/UnaryGrowth.antt) |
| `template` | [TemplateGrowth.value](specs/TemplateGrowth.antt) |
| `import-statement` | [ModuleGrowth.load](specs/ModuleGrowth.antt) |
| `export-statement` | [ModuleGrowth.publish](specs/ModuleGrowth.antt) |
| `decoration` | [ModifierGrowth.decorator](specs/ModifierGrowth.antt) |
| `modifiers` | [ModifierGrowth.list](specs/ModifierGrowth.antt) |
| `summary` | [ModifierGrowth.flags](specs/ModifierGrowth.antt) |
| `initialize` | [PropertyGrowth.initializer](specs/PropertyGrowth.antt) |
| `property-name` | [PropertyGrowth.name](specs/PropertyGrowth.antt) |
| `property` | [PropertyGrowth.item](specs/PropertyGrowth.antt) |
| `annotation` | [AnnotationGrowth.annotate](specs/AnnotationGrowth.antt) |
| `doc-value` | [DocGrowth.value](specs/DocGrowth.antt) |
| `doc-parameter` | [DocGrowth.parameter](specs/DocGrowth.antt) |
| `method` | [MethodGrowth.routine](specs/MethodGrowth.antt) |
| `function` | [MethodGrowth.declaration](specs/MethodGrowth.antt) |
| `field` | [MemberGrowth.field-step](specs/MemberGrowth.antt) |
| `class-member` | [MemberGrowth.member](specs/MemberGrowth.antt) |
| `class` | [ClassGrowth.declaration](specs/ClassGrowth.antt) |
| `decorated-class` | [ClassGrowth.decorated](specs/ClassGrowth.antt) |
| `destructure` | [BindingGrowth.binding](specs/BindingGrowth.antt) |
| `binding-variable` | [VariableGrowth.variable](specs/VariableGrowth.antt) |
| `variables` | [VariableGrowth.list](specs/VariableGrowth.antt) |
| `parameter` | [ParameterGrowth.single](specs/ParameterGrowth.antt) |
| `parameters` | [ParameterGrowth.list](specs/ParameterGrowth.antt) |
| `type-parameters` | [GenericGrowth.list](specs/GenericGrowth.antt) |
| `namespace-body` | [DeclarationGrowth.namespace](specs/DeclarationGrowth.antt) |
| `declaration` | [DeclarationGrowth.category](specs/DeclarationGrowth.antt) |
| `typed` | [UnionGrowth.entry](specs/UnionGrowth.antt) |
| `constraint-body` | [UnionGrowth.constraint](specs/UnionGrowth.antt) |

**Declared** 53 of 53

**Trivial** `rejected-infix`

**Pending** None

## [src/ascii.rt](src/ascii.rt)

**Total with postcondition** — `byte_at`, `is_start`, `lead`, `is_part`, `is_space`, `part_block`, `scan_part`, `scan_digits`, `scan_space`, `newline`

## [src/check.rt](src/check.rt)

**Total with postcondition** — `binary_operator`, `binary`, `children`, `spans`, `check`, `preferred`, `type_issue`, `syntax_issue`, `parse_checked`, `parse_javascript_checked`, `parse_syntax`, `parse_declaration_file_checked`

## [src/kind.rt](src/kind.rt)

**Total with postcondition** — `keyword`

## [src/lexer.rt](src/lexer.rt)

**Total with postcondition** — `new`, `bad`, `line`, `wide_space`, `space`, `comment`, `marker`, `conflict`, `lookup`, `scan`, `general`, `tokenize`

## [src/literal.rt](src/literal.rt)

**Total with postcondition** — `flag`, `digit`, `digits`, `prefixed`, `single_unit`, `numeric_tail`, `number`, `escape`, `quoted`

## [src/name.rt](src/name.rt)

**Total with postcondition** — `decode`, `contains`, `escaped`, `allowed`, `constructor_letter`, `constructor_text`, `word`, `name`

## [src/origin.rt](src/origin.rt)

**Total with postcondition** — `in_doc_function`, `keeps`, `leading`, `boundary`, `compiler_start`

## [src/parser.rt](src/parser.rt)

**Total with postcondition** — `append_nodes`, `group_atom`, `is_name`, `single_line`, `previous_character`, `significant`, `significant_in`, `insert_semicolon`, `quick_name`, `save`, `restore`, `missing_group`, `angle_step`, `matching_angle`, `nested_close`, `reopen`, `mark`, `finish`, `kind`, `at`, `scan_at`, `nth`, `reset`, `bump`, `eat`, `fail`, `expect`, `semi`, `emit`, `leaf`, `take`, `ident`, `enter`, `leave`, `missing_template_brace`, `rescan_template`, `progress`, `split_less`, `identifier_name`, `context_identifier`, `file`, `pass`, `preview`, `probe`, `prepare`, `reparse`, `report`, `sufficient_depth`, `parse`, `parse_javascript`, `parse_declaration_file`

## [src/parser/awaits.rt](src/parser/awaits.rt)

**Total with postcondition** — `await_name`, `passes`, `name_role`, `child_role`, `previous`, `active`, `marked_child`, `node_flag`, `await_flags`, `boundary_token`, `split_statement`, `append_entry`, `schedule`, `may_await`, `plan`, `next_plain`, `mode`, `activate`

## [src/parser/context.rt](src/parser/context.rt)

**Total with postcondition** — `suffix`, `closing_slash`, `attribute_end`, `attribute_string`, `parse_regex`, `template_token`, `template_value`, `parse_template`, `plain_name`, `jsx_escape`, `jsx_ident`, `tag_name`, `jsx_error`, `jsx_expression`, `attributes`, `text_start`, `text_end`, `closes`, `child_error`, `nested_error`, `children`, `same_spelling`, `same_tag`, `closing_name`, `jsx_type_error`, `declared`, `nth_is`, `nth_operand`, `spread_angle`, `adjacent_jsx`, `jsx_follow`, `jsx_resume`, `jsx_attribute_error`, `parse_jsx`

## [src/parser/declaration.rt](src/parser/declaration.rt)

**Total with postcondition** — `parse_declaration`, `type_declaration`, `enumeration`, `module`, `decorator`, `default_modifier`, `modifier_target`, `export_target`, `modifier_kind`, `modifier`, `modifier_with_const`, `modifier_in`, `scan_modifiers`, `parse_modifiers`, `accessor`, `method_kind`, `literal_property`, `parse_property_name`, `initializer`, `parse_binding`, `binding_name`, `element_start`, `binding_element`, `parse_parameter`, `parameter_start`, `parse_parameters`, `parse_function`, `missing_body`, `parse_method`, `import_follower`, `base_start`, `base_end`, `heritage`, `class_name`, `parse_class`, `class_modifier`, `class_follower`, `class_start`, `field_end`, `parse_field`, `constructor_name`, `class_member`

## [src/parser/expression.rt](src/parser/expression.rt)

**Total with postcondition** — `parse_sequence`, `parse_expr`, `contextual_operand`, `definite_arrow`, `exclude_arrow`, `arrow_next`, `member_colon`, `await_colon`, `arrow_colon`, `try_arrow`, `arrow_annotation`, `doc_return`, `arrow_start`, `arrow_signature`, `needs_arrow_block`, `parse_arrow`, `rescan_greater`, `parse_binary`, `constraint_value`, `parse_unary`, `parse_left`, `parse_heritage`, `type_args`, `follows_instantiation`, `operand_start`, `instantiation_member`, `tail_error`, `parse_tail`, `eat_index`, `optional_receiver`, `private_error`, `chain_name`, `take_property`, `parse_chain`, `grouped`, `item_start`, `items`, `parse_property`, `decorated_expression`, `parse_primary`

## [src/parser/external.rt](src/parser/external.rt)

**Total with postcondition** — `marker_child`, `module_declarations`, `import_meta`, `contains_meta`, `is_external`

## [src/parser/greater.rt](src/parser/greater.rt)

**Total with postcondition** — `greater`

## [src/parser/operators.rt](src/parser/operators.rt)

**Total with postcondition** — `precedence`, `next_min`, `continues`

## [src/parser/statement.rt](src/parser/statement.rt)

**Total with postcondition** — `restricted`, `misplaced`, `parse_statement`, `contextual_declaration`, `expression_statement`, `tag_template`, `below`, `template_head`, `single_operand`, `open_template`, `resumes`, `tag_error`, `name_error`, `declaration_step`, `starts_declaration`, `parse_block`, `starts_resource`, `starts_variables`, `missing_list`, `variable_start`, `parse_variables`, `parse_variable`, `condition`, `control_error`, `parse_control`, `required_body_error`, `required_statement`, `parse_for`, `clause_error`, `parse_switch`, `parse_try`, `parse_jump`, `module_name`, `module_name_kind`, `type_specifier`, `parse_specifier`, `parse_specifiers`, `parse_module_specifier`, `parse_module_source`, `attribute_name`, `parse_attribute_list`, `parse_alias`, `import_phase`, `import_bindings`, `import_clause`, `parse_import`, `export_bindings`, `parse_export`

## [src/parser/types.rt](src/parser/types.rt)

**Total with postcondition** — `parse_annotation`, `parse_return_annotation`, `peek_same_line`, `predicate_prefix`, `parse_return_type`, `parse_assertion`, `type_parameter_head`, `expression_bound`, `expression_constraint`, `type_parameter_tail`, `parse_type_parameters`, `parse_type_arguments`, `starts_argument`, `starts_signature`, `signature_modifiers`, `function_type`, `parameter_tail`, `alias_type`, `parse_type`, `type_expression`, `parse_union`, `parse_intersection`, `parse_constituent`, `type_start`, `type_suffix`, `parse_index_type`, `infer_bound`, `parse_infer`, `parse_operand`, `starts_type`, `parse_base`, `starts_doc_parameter`, `doc_prefix`, `anchor_doc`, `parse_doc_value`, `doc_path_end`, `parse_doc_path`, `parse_doc_parameter`, `parse_jsdoc_function`, `entity_head`, `missing_after_dot`, `entity_right`, `entity_name`, `parse_reference`, `parse_attributes`, `parse_template_type`, `parse_tuple`, `tuple_label`, `parse_tuple_member`, `parse_tuple_type`, `mapped`, `mapped_key`, `mapped_modifier`, `mapped_parameter`, `parse_mapped`, `parse_type_body`, `parse_members`, `context_name`, `is_index_signature`, `parse_index_signature`, `type_follower`, `type_member_start`, `parse_member`, `parse_signature`, `member_end`

## [src/punctuation.rt](src/punctuation.rt)

**Total with postcondition** — `punctuation`
