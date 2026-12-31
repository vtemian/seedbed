# TypeScript in Rattle

This is a self-contained TypeScript and TSX frontend for UTF-8 files. The library
and three Linux executables are written in Rattle. TypeScript 5.9.3 supplies the
test oracle and the spelling and numbering data for generated tables. The
executables do not invoke TypeScript, Node, Rust, Python or an external parser.

**Verdict.** AnTT checks termination of the whole library and an exact result
contract for `parse` and `parse_checked`. For every byte string, dialect and proposed
output, the implemented parser returns that output if and only if the
[operational grammar](specs/File.antt) derives it. The comparison includes all
node rows or the first diagnostic. The grammar uses the parser's 256-level
depth limit. Its recursive agreement proof covers all 54 linked goals.
For ordinary results, equality with the parser’s output is equivalent to
an ordinary derivation at some finite limit. A depth error rules out an
ordinary result at any smaller or equal limit.

Raw success requires the exact encoding of a unique recursive program
tree, with EOF at the source length and the same statement runs at every
budget of at least 256. Checked success also requires in-bounds spans and
ordered binary operands. An ordinary syntax refusal excludes a program
tree at every budget. Failure of the tree check requires a stable program
tree that violates the check. Ordinary lookahead agrees with selection
from a raw scan at the actual restart offset, even inside a previously
scanned token.

[StatementInduction.settled](specs/StatementInduction.antt) constructs
an ordinary answer for every input in either dialect at a depth budget
of seven plus eight times its byte length. It proves stability for the raw
and checked grammars at every greater budget. This is a sufficient bound
in the specification. The executable still uses 256.

[`sufficient_depth(bytes)`](src/parser.rt) computes this bound for a
UTF-8 byte count. It returns `None` if and only if the result exceeds
the largest 64-bit `usize`. [SourceDepth.exact](specs/SourceDepth.antt)
equates every returned value with the bound in the specification.
`SourceDepth.sufficient` shows that a file result verified at that limit
has an ordinary answer, even when the answer is a syntax error.
Computing the bound alone does not change the active parser limit.

[FileResult](specs/FileResult.antt) connects `parse` and `parse_checked`
to that construction. Each result equals the corresponding ordinary
answer exactly when the parser returns a tree or a diagnostic other than 2321.
Equality holds unconditionally if the sufficient budget fits in 256.
In particular, diagnostic 2321 implies the sufficient budget exceeds 256.

[DeclarationFile](specs/DeclarationFile.antt) specifies
`parse_declaration_file` and `parse_declaration_file_checked` using one
script pass. Their unconditional contracts require exact results and
the same depth stability, sufficient bound and 2321 implications. The
checked path uses the same decision on the encoded recursive tree.
The `settled` postconditions of all four entry points include
[FileResult.Sufficient](specs/FileResult.antt) on every ordinary result.
They prove the exact answer across all finite ordinary derivations and
at every limit above or equal to the sufficient bound, even if that
limit is below the one used to parse. [FileBudget.StableAt](specs/FileBudget.antt)
and `FileResult.agrees` prove this for any limit. The executable contracts
instantiate those theorems at 256. At any limit large enough for the
input, the same result follows without assuming an ordinary return.

The following language and path theorems use the ordinary file entry.

[Language](specs/Language.antt) defines tree acceptance by existence of
a program derivation at some finite depth. Checked acceptance additionally
requires the structural tree checks. Both ordinary entry points have a
`language` postcondition. On ordinary results the returned rows encode
the unique accepted tree, or the reported diagnostic rules out every
accepted tree. On depth exhaustion the theorem classifies the ordinary
reference answer separately. That answer either encodes an accepted
tree or gives a non-depth diagnostic with no accepted tree. The proof
does not run a deeper parser in the executable.

The [rule budget theorem](specs/ProductionBudget.antt) covers all 54
constructors of the recursive grammar. For a complete call, it constructs
an ordinary answer from the initial parser state and rule arguments.
The supplied output slots in the goal pattern are ignored. The result
includes the final parser state and the return value. Both stay unique
at every limit from `depth + 7 + 8 * length(source)` upwards. The two
binary outcomes use one precedence rule. The proof requires a valid
cursor, no outstanding depth error and the [entry conditions](specs/ProductionBudget.antt)
shown for the rule. These include the opening token of a template, the
head of a variable declaration and the starting mark of a control statement.

Six intermediate cases describe prefixes. These are comma sequences,
binding items, selected binding elements, switch cases, a switch clause
and a block prefix. For each ordinary prefix run the proof gives the
same run and its [prefix contract](specs/ObligationsAt.antt) at every
larger limit. It does not choose a unique stopping point for a prefix.
Allowing one less unit in the common entry condition broke the proof of
`ready`. This checks the derivation of the bound, without claiming it is
minimal.

[GoalConvergence](specs/GoalConvergence.antt) compares two calls with the
same [entry](specs/GoalEntry.antt), including the parser state and rule
parameters. If both calls return ordinary results, their final states
and return values agree, even at different limits. A depth failure
excludes an ordinary answer at any smaller or equal limit. The prefix
cases above have no such uniqueness claim. [NestedProductions](specs/NestedProductions.antt)
applies the rule theorems to calls reached in an accepted program and
retains the type decision at each visited type entry.

The [checked-file theorem](specs/CheckedFile.antt) is the `verified`
postcondition of [parse_checked](src/check.rt). It combines the unique
raw tokenization and initial selection with exact grammar agreement,
the recursive tree and EOF, a reason for each failure, and both depth
guarantees. Contextual scans use the source at the parser’s restart
position. The parser does not take a precomputed token vector.

[SyntaxOrder](specs/SyntaxOrder.antt) specifies how later syntax checks
select a diagnostic, following [Lean's ordering](../../lean/Spec/TypeScript/Full/CheckOrder.lean).
An issue records its first byte, check priority and exclusive end byte.
The earliest byte wins, then the lowest priority number, then the first
visit in preorder. [SyntaxScan](specs/SyntaxScan.antt) proves that a single
pass over the postorder rows can implement this policy. For tied keys,
compare the first row of each subtree in ascending order, then its root
row in descending order. This puts a parent before its first child.
Reversing the second comparison broke the child case of `first` in AnTT.
The proof requires each visit to report its best local issue or to rule
out every local issue.

Call [syntax_issue](src/check.rt) on the rows returned by `parse_checked`
or `parse_declaration_file_checked`. Pass `restricted = true` for MTS and
CTS, including their declaration files. The return value is `None` or
`Some((start_byte, priority, end_byte))`. The [AnTT postcondition](specs/TypeChecks.antt)
applies to every recursive tree encoded by those rows. It proves that
`None` is equivalent to absence of the following seven issues and that
a reported issue wins in preorder.

| Lean alternative | Priority | TypeScript diagnostic |
| --- | ---: | ---: |
| `tuple_check.optional_rest` | 190 | 5085 |
| `tuple_check.trailing_optional` | 191 | 5086 |
| `tuple_check.misplaced_rest` | 192 | 5087 |
| `jsdoc_type_check.documentation_only` | 324 | 8020 |
| `jsdoc_type_check.prefix` | 325 | 17020 |
| `jsdoc_type_check.postfix` | 326 | 17019 |
| `angle_check.assertion` | 332 | 7059 |

For ordinary files, `parse_syntax(source, tsx, restricted)` combines these
steps. [SyntaxFile.Exact](specs/SyntaxFile.antt) proves each outcome in
both directions. An outer `Err` preserves an error from `parse_checked`.
An `Ok(Err(issue))` requires the unique first issue on the grammar tree.
An `Ok(Ok(nodes))` requires the exact encoding of that tree and absence
of all seven issues. Declaration files use the separate two-step path above.

[SyntaxFile.Language](specs/SyntaxFile.antt) removes the fixed depth from
the result specification. For every input and both flags, the result has
the following meaning exactly when it is free of depth exhaustion.

- An outer error is an ordinary checked failure at some finite depth.
- A clean result encodes a well-formed program derived at some finite
  depth with no issue from the seven rules above.
- A syntax issue wins on a well-formed program derived at some finite depth.

Each characterization works in both directions. The sufficient budget
theorem rules out exhaustion when `7 + 8 × source bytes ≤ 256`. Longer
files also have the stated meaning whenever the parser finishes without
a depth error. This proof leaves the executable depth limit unchanged.

The postfix test compares the wrapper's start with its operand's start.
[TypeOperandAgreement.Classified](specs/TypeOperandAgreement.antt) retains
the successful operand derivation in the [parse_operand result](specs/OperandResult.antt).
For a valid input cursor and a nullable or non-nullable root, it proves
that the sole child is a type and that the start comparison holds exactly
when the grammar consumed a suffix. The local issue then has priority 326
for a suffix or 325 for a prefix. A prefix question mark restarts scanning
one byte later. A prefix exclamation consumes a nonempty token. A suffix
retains the operand's original start even after indexing or an array type.
Classifying suffixes as prefixes failed verification.

Tuple optional elements have their own kind. AnTT rejected mutations
that reversed either the operand comparison or the order of tied roots.
The compiler reports both postfix markers of `let x:number!!;`. The
outer marker wins under Lean's preorder rule.

[TupleIssues](specs/TupleIssues.antt) checks named tuple members. An optional
rest member requires three consecutive leaf children before its type
subtree, an ellipsis, an identifier and a question mark. An optional rest member marks the entire
member. A misplaced rest or optional wrapper marks just the type. Both
can apply to `[...xs?: number[]?]`. The proof compares all local candidates
by byte start and priority even if the rows lack span containment. Changing
the wrapper diagnostic to start at the member broke the AnTT proof.

The other 345 checks in Lean's inventory remain outside this pass,
including tuple element ordering, dotted type arguments and the module
restriction on generic arrows.

[StatementOrder](specs/StatementOrder.antt) proves that each statement
in a file, block or switch clause advances the preceding byte end strictly.
The cursor proof uses uniqueness of the next token at a fixed offset.
Each byte in a consumed list belongs to exactly one statement's half-open
range from the preceding end to its own end. This includes leading trivia.
The number of statements cannot exceed the number of bytes consumed.
For a well-formed view the first significant token starts within those bounds,
possibly at the end. [ActionResult.Checked](specs/ActionResult.antt)
applies this to the checked file. A final observation of EOF accounts for
trivia after the last statement. Including the right endpoint in the
membership rule broke the proof.

The nested view distinguishes ordered children, binary operand roles
and the fields of `for` statements in the file and in retained blocks,
switch clauses and control bodies.
[NestedFields](specs/NestedFields.antt) follows calls from the actual
file derivation to a successful block at any depth. When the block's
output is a prefix of the final rows, [BlockFields](specs/BlockFields.antt)
identifies its exact subtree, closing delimiter and ordered statement
fields. Changing the required closing token to an opening brace broke
the proof. The prefix condition excludes discarded speculative rows.
[ClauseFields](specs/ClauseFields.antt) locates the list of statements
after each retained case or default label. [FlowFields](specs/FlowFields.antt)
identifies the condition and body in `if`, `while`, `with` and `do` statements.
The two arms of an `if` with an `else` occur after the condition. A `do`
body precedes its condition. Reversing this order in the specification
broke the construction. Each arm carries its own loop field evidence
even if the statement has no surrounding braces.
For a statement in the file or in any number of nested statement
blocks, [StatementPath](specs/StatementPath.antt) needs only a path in
the returned view. Following an earlier sibling or entering a block
recovers a statement's source position and loop, block or control fields.
[StatementDispatch](specs/StatementDispatch.antt) derives these fields
from the returned kind. The block case supplies both observed braces
and the intervening list. Each empty statement is a leaf whose start
and end match the semicolon token observed from the previous cursor.
The extended path
`Reach` can alternate between blocks and the statement children of
`if`, `while`, `with` and `do` at arbitrary depth. [ArmPath](specs/ArmPath.antt)
rules out selecting the condition as a body by separating expression
and statement node kinds. [LoopPath](specs/LoopPath.antt) recovers the
body of a classic `for`, `for-in` or `for-of` as its last child, including
when a clause is omitted or the body has no braces.
[SimpleFields](specs/SimpleFields.antt) identifies the single expression
of an expression statement and the two children of a labeled statement.
The identifier starts at the label's start, and the statement ends at
the label's end. The statement remains reachable under any number of
labels, including in an unbraced control body.
[SwitchFields](specs/SwitchFields.antt) constructs the discriminant and
case block, preserving each clause's ordered list of statements. A case
has a leading expression. A default clause has none.
For every completed clause in a successful switch, the
[boundary proof](specs/SwitchPath.antt) observes the next significant
token from the clause's end byte. It must be `case`, `default` or `}`.
A prefix ending at EOF can still report a missing brace. The
`switch-boundary` group exercises all four endings, implicit semicolons
and incomplete labels and bodies in TS and TSX.
[SwitchPath](specs/SwitchPath.antt) excludes the leading expression when
descending to a statement in a clause. Changing the case block kind to
269 or treating a default as a case broke the derivation.
[HandlerFields](specs/HandlerFields.antt) requires the protected block
and either a catch clause, a finally block or both. A catch clause
contains its optional variable declaration before its body.
[HandlerPath](specs/HandlerPath.antt) follows any of the three blocks to
both brace tokens and the statement list between them. The block itself
can be selected even when the list is empty.

[JumpFields](specs/JumpFields.antt) connects the keyword and next
significant token in the source to the children of `break`, `continue`,
`return`, `throw` and `debugger`. The two labeled jumps contain one
identifier when a label follows on the same line. A return value and
a thrown value each occupy a single expression subtree. A newline after
`throw` produces a zero-width identifier at the end of the keyword.
For both expressions the [grammar](specs/JumpRules.antt) allows `in`
even in a function inside a `for` initializer and restores the surrounding
context on success.

[SignatureLists](specs/SignatureLists.antt) constructs the ordered
children of any successful generic list or parameter list, given an
initial forest of rows. The former contains only type parameters (169)
and the latter only parameters (170). This includes bracketed index
signatures and lists with trailing commas. The child kinds alone leave
the span endpoints free. The encoding proof fixes the actual spans
when constructing each list. Reversing the endpoints there or changing
the required child kind to decorator (171) failed verification.

[SignatureFields](specs/SignatureFields.antt) proves that a successful
arrow signature splits uniquely into its type parameters, value
parameters and optional result type. The result can be a type predicate.
The [parser](src/parser/expression.rt) carries this postcondition even
for a signature parsed speculatively. Swapping the two lists in the
specification broke both uniqueness and construction.

[ArrowFields](specs/ArrowFields.antt) connects the probe result to
the emitted children. The async flag selects the optional modifier.
The return annotation flag is true exactly when the result type slot
is occupied. An empty parameter list cannot borrow the last row of
the surrounding expression. A single bare parameter has no result
type. Substituting the definite signature flag for the annotation flag
failed verification.

[MethodFields](specs/MethodFields.antt) connects the signature and
optional block to the rows built by `parse_method`. It keeps the original
declaration mark and any children emitted before the signature. A body
has an opening brace, an ordered statement list and a closing brace at
the declaration's end. Function expressions require the body. Substituting
a module block for the body failed verification.

[ModifierFields](specs/ModifierFields.antt) shows that the ordered
keyword leaves and decorator subtrees determine all four flags returned
by `scan_modifiers`. Treating a decorator as an async modifier broke
the construction.

[FunctionFields](specs/FunctionFields.antt) relates the keyword,
optional generator marker and name to the significant source tokens.
The generator marker and name, when present, are leaves before the
signature. An omitted name requires an expression or a default declaration.
Reversing the default condition broke the proof.

[DeclarationKinds](specs/DeclarationKinds.antt) recovers the successful
declaration branch from the returned root kind and preserves the run of
the modifier scanner. [FunctionPath](specs/FunctionPath.antt) combines
these results. A direct block child of a function declaration must be
its body, including when empty. [StatementPath](specs/StatementPath.antt)
can enter that block and continue through its statements using just the
returned tree. Specifying a class root for the function branch or
following a decorator in place of the block failed verification.

[HeritageFields](specs/HeritageFields.antt) constructs ordered
heritage clauses for classes and interfaces. Each clause starts with
an observed `extends` or `implements` keyword. Each base is an
expression with type arguments (234), whether the preceding expression
chain already built that node or the base parser adds it. Each list entry
retains [the recursive layout](specs/ChainFields.antt) of the expression,
followed by its ordered type arguments. The proof uses uniqueness of
the encoded forest to identify the entry with the result of the base
parser. Reversing the entry's source span broke that proof.

[KeyFields](specs/KeyFields.antt) distinguishes a literal property
name from a computed one. A literal produces a leaf at the token's span.
A computed key encloses one expression subtree between observed square
brackets. Substituting a closing parenthesis failed at the token kind.

[MemberHead](specs/MemberHead.antt) constructs the modifiers, optional
generator marker, property key and optional question mark in that order.
[InitialFields](specs/InitialFields.antt) reads the colon before a type and
the equals sign before an initializer. [PropertyFields](specs/PropertyFields.antt)
proves that, for a given source position, the combined children split
uniquely into the optional annotation and optional initializer. A definite
assignment marker requires a non-optional property. An index signature
has parameter children followed by an optional annotation. Substituting
type parameters for parameters or a colon for the equals sign failed
verification.

[MemberFields](specs/MemberFields.antt) covers every class member,
including empty members and static blocks. [ClassFields](specs/ClassFields.antt)
proves that class declarations and expressions emit the incoming modifiers,
optional name, type parameters, heritage clauses and members in order.
Each member begins at the next significant token after the opening brace
or previous member. The closing brace ends the class span. Substituting
a closing parenthesis or giving a static block a different kind broke
verification.

[ClassPath](specs/ClassPath.antt) and [MemberPath](specs/MemberPath.antt)
let the statement proof enter a direct block of a method, constructor,
accessor or static block of a class declaration. Both braces and the
statements between them are recovered, including an empty body. The
closing brace also ends the member. Treating a type parameter as a
class member broke the header proof.

[NamespaceFields](specs/NamespaceFields.antt) relates each name to the
source token, including quoted external module names. A dotted name has
a nested module declaration after its name leaf. A braced declaration
has a module block with its own opening brace, statement list and closing
brace. [NamespacePath](specs/NamespacePath.antt) follows any number of
these dotted children and recovers statement fields inside the module.
The route excludes modifiers and names as possible module blocks.

[BindingFields](specs/BindingFields.antt) distinguishes identifier leaves
from object and array patterns. It records both delimiters and the commas
between elements. An omitted element is a zero-width node before a comma
in an array. [VariableFields](specs/VariableFields.antt) orders the
binding, optional exclamation mark, annotation and initializer. Reversing
the final two fields failed verification.
[VariableListFields](specs/VariableListFields.antt) recovers the leading
keyword or `await using`, declarations and separators, including the
optional final comma. [VariableStatementFields](specs/VariableStatementFields.antt)
recovers the modifier prefix, one declaration list and the end position
with or without an explicit semicolon. Both the direct statement path
and the declaration path carry this guarantee.

[EnumFields](specs/EnumFields.antt) recovers the modifier prefix, keyword,
name and braces of each enum declaration. The members follow in source
order. Each has a literal or computed property key and an optional
initializer introduced by an equals sign.

[AliasFields](specs/AliasFields.antt) and [InterfaceFields](specs/InterfaceFields.antt)
recover the name and type parameter list after the modifier prefix and
keyword. Aliases require an equals sign, a type or an `intrinsic` leaf
and a semicolon or implicit end. Interfaces have heritage clauses followed
by a braced list. [TypeBodyFields](specs/TypeBodyFields.antt) constrains
the order, spans and root kinds of those members. Swapping the heritage
and member lists failed verification.

[CompilerKinds](specs/CompilerKinds.antt) tabulates eight TypeScript
5.9.3 predicates from `Unknown` through `JSDocNamepathType`, the range
used for the generated parser constants. [KindAgreement](specs/KindAgreement.antt)
proves both directions of the category comparisons. Class, object and
type member kinds agree exactly. The compiler also counts a recovery
node (`MissingDeclaration`) as a statement and expression. It includes
spreads and holes as expressions and JSX in its left-hand-side
category. The type comparison uses tuple items and lists six extra kinds
including `IntrinsicKeyword` and `NamedTupleMember`. The file proof
requires compiler statement membership for every statement reached by
the control paths. These comparisons cover categories of results. They
leave the question of which source strings produce each result open.

[CompilerOperators](specs/CompilerOperators.antt) records every binary
rank, associativity and assignment operator reported by TypeScript 5.9.3
over all 359 syntax kinds. Binary ranks start one above the conditional
operator after subtracting its precedence. Zero denotes a nonoperator.
Rattle checks `precedence` and `next_min` against those tables. Lowering
the rank of exponentiation broke the first contract. The recursive tree
proof uses the generated ranks and right operand rule on both sides
of a binary node. [AssignmentRules](specs/AssignmentRules.antt) requires
both a compiler assignment operator and a left-hand-side expression.
[Assignments](proofs/Assignments.antt) proves that the implementation's
test gives this answer after a successful binary parse. The
[tree proof](specs/AssignmentFields.antt) requires this category on the
actual left child. Comma expressions have their own construction.

[InfixTokens](specs/InfixTokens.antt) specifies the byte boundaries of
`>`, `>=`, `>>`, `>>=`, `>>>` and `>>>=`. The two exits of
`rescan_greater` require the entire returned state to agree exactly
with that relation. A token other than a single greater-than sign
leaves the state unchanged. A raw greater-than token changes only its
kind and exclusive end. If its start does not point at a greater-than
byte, the result has kind zero and an empty span.

[AssignmentSpelling](specs/AssignmentSpelling.antt) specifies all sixteen
assignment operators by source bytes, token kind and exclusive end.
For a successful `parse_binary` from a valid cursor, the next token
matches an assignment kind and end if and only if those bytes spell the
corresponding operator at its start. The last scan in the binary chain
rules out stopping on a raw `>` at `>>=` or `>>>=`. Dropping the exclusion
of `=>` from the spelling of `=` failed the reverse implication.
The tree postconditions of `parse_expr` retain the spelling of each
assignment leaf through the recursive right operand.

Run `node oracle.mjs tree assignment-operators ../bazel-bin/typescript/tree`
from this directory and repeat with `tokens` for both occurrences of
`tree`. The 110 cases exercise UTF-8 trivia, right operands, missing
operands, invalid targets and neighboring operators in TS and TSX.
The operator theorem does not equate errors at every grammar boundary.
For `a+b=c`, Rattle reports TS1005 in `parse_expr`. Lean's
[assignment fallback](../../lean/Spec/TypeScript/Full/AssignmentRun.lean)
leaves the equals sign for the enclosing rule.

[BinaryFields](specs/BinaryFields.antt) gives `parse_binary` a recursive
tree postcondition on every success. Each infix node has the left operand,
the operator leaf and the right operand, in that order. The right operand
must start at a stricter precedence unless the operator is exponentiation.
Changing the comparison at that threshold failed verification. Casts and
`satisfies` carry a type as their second child. The unary case uses the
[recursive operand proof](specs/UnaryFields.antt) from `parse_unary`.
Prefix operators have a single operand. Prefix and postfix updates wrap
a left-hand-side expression. An angle-bracket assertion has a type
followed by a recursively interpreted operand. Reversing those children
failed verification. The JSX case retains the root kind, span and
recursive layout evidence from [JsxAgreement](specs/JsxAgreement.antt).

[PowerAgreement](specs/PowerAgreement.antt) relates the two exponentiation
guards to the compiler's `isUpdateExpression` switch. A successful outer
unary parse at `**` must have started with an update expression head in
the current dialect. One guard checks the outer prefix, including angle
assertions. The other catches `await` even when parsed as an identifier
with optional suffixes. The proof gives both directions for each guard
on its branch. Changing the excluded keyword from `await` to `async`
in the generated predicate broke both proofs.

[ChainFields](specs/ChainFields.antt) follows the receiver recursively
through ordinary and decorated left-hand-side expressions. Properties
end with an identifier or private name. Indexing keeps one grouped
expression, even for a comma sequence. Calls have a receiver, an
optional `?.` leaf, type arguments and value arguments. Swapping the
two lists broke the proof. Only arrays can have omitted elements
among their values and spreads. Constructors and heritage clauses
use separate rules. [PrimaryFields](specs/PrimaryFields.antt) distinguishes
leaves, meta-properties, groups, arrays, objects and templates at the
base of a chain. [CallFields](specs/CallFields.antt) preserves the
order of the members of each object. Each member has one of the six
[object property kinds](specs/ObjectFields.antt) and spans the tokens
consumed by the property rule. [FunctionExpression](specs/FunctionExpression.antt)
requires a final block in a function expression, with the same end as
the enclosing function. This holds without a cursor or initial forest
invariant. Substituting an empty statement for the block broke the proof.
Function headers and class expression children remain open here.

A `new` node has a constructor target followed by type arguments and
value arguments. Swapping the two lists failed verification. The target
can itself contain a `new` node. The proof recurses on the nested
constructor run. In target mode, the chain cannot add a direct call
or an optional suffix. Parenthesized targets can contain a separate
ordinary expression.

For a tagged template the last child follows
[TemplateFields](specs/TemplateFields.antt). The same proof applies to
untagged value templates. A template with substitutions has one head
and a sequence of spans. Each span groups its expression with a middle
token or the final tail. [TemplateSpelling](specs/TemplateSpelling.antt)
recovers the closing brace byte from the scanner at a valid cursor.
Each substitution establishes this cursor from the preceding template
token and the expression run. Starting the rescan at the end of the
brace or giving a middle token the head kind broke verification.

The left edge uses the stopping condition of the preceding right operand.
Rescanning after closing a binary node preserves the next operator and
its context. If that operator could belong to the previous right operand,
the previous parse could not have stopped. This excludes a left-nested
chain of exponentiations. Parentheses and type assertions can reset the
left-edge constraint.

[AssignmentFields](specs/AssignmentFields.antt) follows the recursive
`parse_expr` calls, including the calls from expression-bodied arrows.
Starting at a valid cursor with a well-formed preceding forest, success
produces a binary tree as above, a yield with its optional star and
operand, an assignment, a conditional or an arrow. A conditional has a
test, a question mark, a true arm, a colon and a false arm. Swapping the
arms failed verification. Arrows carry their signature and either an
expression or a braced statement list.

[SequenceFields](specs/SequenceFields.antt) groups comma expressions
to the left. [SourceFields](specs/SourceFields.antt) uses these trees
for expression-valued module specifiers. It recovers attribute keys,
assignment expressions, separators and braces for `with` and `assert` lists.
[SpecifierFields](specs/SpecifierFields.antt) checks named imports and
exports, including the optional name before `as`.
[EntityFields](specs/EntityFields.antt) recovers nested qualified names.
It distinguishes the last name's end from a dot consumed before `<`.

[ModulePath](specs/ModulePath.antt) connects both entry paths for
imports and the declaration path for exports to the statement proofs.
[ImportFields](specs/ImportFields.antt) separates ordinary imports with
an optional clause from aliases with a qualified name or an external
module reference. [ExportFields](specs/ExportFields.antt) distinguishes
namespace names, assignment operands, local lists and re-exports.

[StatementDispatch.cover](specs/StatementDispatch.antt) constructs
one of 17 field layouts for every kind in the grammar's statement set.
The 30 kinds are 242 through 260, 263 through 268, 271 through 273,
278 and 279. Extending the coverage premise to 269 without adding a
layout failed at that kind. [StatementPath.through](specs/StatementPath.antt)
returns this classification for each supported path in either public
parser's tree. The result retains a scanner observation at the preceding
cursor, linking the reported start of the statement to its first token.
This includes simple statements reached through an unbraced control
body. The field detail varies by kind. For instance, an empty
statement has an observed semicolon and no children, while a loop's
layout identifies its body and leaves the header to the loop rules.

[CompilerFields](specs/CompilerFields.antt) gives an independent child
layout for 148 syntax kinds. [The inventory check](compiler.mjs)
requires each kind from `FirstNode` through `SourceFile` exactly once,
except `SyntheticExpression`, `MissingDeclaration` and
`ImportTypeAssertionContainer`. It also requires JSX text and the eight
JSDoc types numbered 313–320.
[The generator](generate.mjs)
calls TypeScript 5.9.3's `forEachChild` on a probe for each kind and reads
the visited members from `typescript.d.ts` with the compiler's type checker.
This recovers order, single versus array, optionality and inherited
fields such as the body of a `do` loop. It resolves generic base fields
on the concrete type, including object literal properties. The compiler
visits `questionDotToken` on `new` and tagged templates even though those
interfaces omit it. The generated layout requires absence for `new` and
allows an optional token on the tag. Evidence arguments use field names
in alphabetical order. Only the resulting tree uses visitor order.

[StatementAgreement.prove](specs/StatementAgreement.antt) requires that
layout on each statement reached by [the paths](specs/StatementPath.antt)
in either parser's output. It uses [resolved loop slots](specs/LoopAgreement.antt)
for the header and body, [modifier lists](specs/DeclarationAgreement.antt)
for each declaration, [signatures](specs/SignatureAgreement.antt) for
types and functions, and [module fields](specs/ModuleAgreement.antt)
for imports and exports. The [expression proof](specs/ExpressionAgreement.antt)
follows tree actions from comma expressions through primary expressions
and recovers a single expression node with the specified endpoints.
The alias in `import x = require("p")` requires an ordinary identifier.
Swapping the two arms of `if` in the generated schema broke the proof,
as did substituting an import clause for that identifier.

[BinaryAgreement](specs/BinaryAgreement.antt) proves the compiler layouts
recursively on the successful output of `parse_binary`. For a binary
operator it requires expression operands separated by exactly one
`BinaryOperatorToken`. For `as` and `satisfies` it requires an expression
followed by a type. Moving the operator before its left operand in the
generated layout failed verification. The checker’s operator predicate
is equivalent to the compiler predicate on all kind numbers.

[OperandAgreement](specs/OperandAgreement.antt) extends this proof through
assignment, comma, conditional, yield and arrow expressions. The actual
`parse_expr` and `parse_sequence` contracts require it on success given
the cursor and forest invariant. It covers the order of the arrow's
modifiers, type parameters, parameters, return type, arrow token and body.
[UnaryAgreement](specs/UnaryAgreement.antt) continues through prefixes,
updates and assertions. [ChainAgreement](specs/ChainAgreement.antt) checks
receivers, constructor targets and heritage expressions. Exchanging the
type and value argument slots of a call broke the proof.
[ElementAgreement](specs/ElementAgreement.antt) checks value lists and
the single expression in each spread. [PrimaryAgreement](specs/PrimaryAgreement.antt)
covers groups, collections and meta-properties. [TemplateAgreement](specs/TemplateAgreement.antt)
checks each substitution and its following literal through the tail.
[SignatureAgreement](specs/SignatureAgreement.antt) checks the full visitor
order at the function and class expression entry points. Both require a
valid cursor and an encoded forest. For a function the prefix is the
optional `async` token. The result includes a mandatory block, even for
anonymous generators. Changing the required body to an identifier broke
the proof. For a class the caller supplies the modifier prefix. The
`decorated_expression` proof recovers this prefix from the modifier run,
including the decorators, and [ClassPath.locate](specs/ClassPath.antt)
applies to each direct member. The separate chain proof keeps only the
final block for function expressions and the root for class expressions.

[JsxAgreement.derive](specs/JsxAgreement.antt) follows successful
`parse_jsx` derivations through opening and closing elements, self-closing
tags and fragments. [JsxNames](specs/JsxNames.antt) checks receiver,
dotted and namespaced names. [JsxLists](specs/JsxLists.antt) keeps ordered
attributes and children, including recursive evidence for nested elements
in either list. [JsxContainers](specs/JsxContainers.antt) distinguishes
a spread attribute from a child expression with an optional spread token.
The corresponding parser functions have compiler layout postconditions.
Moving the closing tag before the children, reversing namespace fields
or restricting a spread attribute to an identifier broke the proofs.

[JsxTree.Checked](specs/JsxTree.antt) stops at type arguments and the
expressions inside braces. These fields must have the compiler's root
categories. The separate expression proofs also classify the roots inside
groups, arguments and substitutions without recursively checking all
their children.

The public [statement result](specs/StatementPath.antt) includes the
recursive operand proof for expression statements and the expression
children of `return` and `throw` on a stated path. It distinguishes a
bare return and the zero-width identifier after a line break following
`throw`. For variable statements [VariableAgreement](specs/VariableAgreement.antt)
checks the declaration list and each declaration, including its binding
name, optional exclamation token, type and initializer.

[ParameterGuard](specs/ParameterGuard.antt) relates each parameter
derivation to the compiler's receiver, rest, binding and optional token
tests. A failed name check distinguishes private identifiers, reserved
words and missing names. A diagnostic already on a token takes priority.
[ArrowGuard](specs/ArrowGuard.antt) lifts the check through a parameter
list, including its last attempted element. A speculative signature
failure restores the original parser unless the failure is depth
exhaustion. A definite signature propagates the failure. This describes
the Rattle decision. The compiler can recover a malformed parameter and
commit to an arrow after Rattle has rolled back.

[FormalGrammar](specs/FormalGrammar.antt) defines the ordinary parameter
production for both conditional type modes. Modifiers see the decorator's
await context. The parameter recovers the original async context on a
successful modifier scan. A `this` receiver then takes only its annotation.
A modified receiver reports TS1433 at the original end offset before any
modifiers. Moving that offset past the modifiers broke both directions
of [FormalCorrespondence](specs/FormalCorrespondence.antt). An ordinary
name or pattern can have a rest marker, a question mark, a type and an
initializer. The proof preserves the exact recursive calls through the
first failure. This grammar does not add the Lean type probe's recovery
of missing or private parameter names.

[FormalListGrammar](specs/FormalListGrammar.antt) covers lists in parentheses
and brackets. The `parameter_start` postcondition proves the start decision
for every token kind. Either closer or EOF stops the loop. The opening
delimiter determines which closer is required. Unexpected keywords and
other invalid starts have distinct errors. [FormalListCorrespondence](specs/FormalListCorrespondence.antt)
preserves each parameter request through a trailing comma, a failed item
or a progress error. Forcing conditional types on only for the rejected
parameter broke both directions.

The [parameter postconditions](src/parser/declaration.rt) require the
[recursive grammar result](specs/PhraseResult.antt) on all nine returns
of `parse_parameter` and all five returns of `parse_parameters`. At depth
limit 256 the grammar derives a state and result if and only if the
parser returns them. Ordinary results persist at larger limits. A valid,
fresh cursor with the phase-one budget suffices to avoid depth exhaustion.
Requiring parentheses in both modes broke all five list proofs.

[SignatureRows](specs/SignatureRows.antt) checks parameter fields in
order. [GenericAgreement](specs/GenericAgreement.antt) does the same for
type parameters. When a constraint parses as an expression,
[GenericTailAgreement](specs/GenericTailAgreement.antt) proves that the
copied expression follows the default type in the emitted tree.
[BindingTree](specs/BindingTree.antt) recurses through destructuring
patterns, including holes in arrays and shorthand and renamed properties
in objects. [BindingRows](specs/BindingRows.antt) checks each element's
rest token, key, nested binding and initializer. A shorthand identifier
occurs once. [DecoratorAgreement](specs/DecoratorAgreement.antt)
identifies a single left-hand-side expression and its chain. Swapping the
rest token and key or requiring a bare identifier for the decorator
operand broke the corresponding proof.

[NestedFields](specs/NestedFields.antt) classifies statements in retained
blocks and switch clauses. In both public file results a path to a
successful binary, unary, assignment, sequence, JSX, decorator, binding
or parameter-list call identifies its emitted rows. This includes type
parameter lists. Assignments, sequences, binding patterns and both kinds
of parameter list require a valid entry cursor and preceding forest.
The proof identifies those same rows in the returned tree when later
actions preserve them. A rolled-back speculative attempt need not appear
in the final tree. Calls that bypass the list rules, such as a single
unparenthesized arrow parameter, are outside the list theorem.

### File and declaration fields

[SourceAgreement](specs/SourceAgreement.antt) constructs the source file
layout in the raw and checked file results. Each top-level statement has
a statement kind and its own layout. The final child is a zero-width
end-of-file token at the source length. [ContainerAgreement](specs/ContainerAgreement.antt)
checks module blocks, case blocks and their clauses, and the optional
binding and required block of a catch clause. Replacing the end token
or swapping the two catch fields broke verification.

[EntityFields](specs/EntityFields.antt) checks qualified names recursively.
[HeritageAgreement](specs/HeritageAgreement.antt) checks the base expressions
in a heritage clause. [EnumAgreement](specs/EnumAgreement.antt) checks
each member's property name and optional value. Omitted expressions in
array literals and patterns have no children and zero width.

[ImportClauseFields](specs/ImportClauseFields.antt) takes a condition on
the default binding that the import caller establishes. The clause
places it before any namespace or named bindings. [SpecifierFields](specs/SpecifierFields.antt)
requires a local identifier on imports and allows module export names
on exports. [ExportFields](specs/ExportFields.antt) covers namespace
re-exports, including string names. [ImportFields](specs/ImportFields.antt)
distinguishes qualified names from external module references.
[SourceFields](specs/SourceFields.antt) checks each import attribute's
key and value and ties the braces of type import options to the source
under the cursor and forest invariant. Reversing the key and value
broke the proof.

### Members and JSDoc types

[MemberAgreement](specs/MemberAgreement.antt) proves the layout for
each of the eight class member kinds. [TypeSignatureAgreement](specs/TypeSignatureAgreement.antt)
takes the prefix emitted before a call, construct, method or accessor
signature. [TypeMemberAgreement](specs/TypeMemberAgreement.antt) proves
that prefix from the modifier and name runs. It also checks index and
property signatures. The file results retain each direct member of a
class or interface declaration on the statement paths. The proof uses
uniqueness of the decoded rows to identify the member's children.

[ObjectHeadAgreement](specs/ObjectHeadAgreement.antt) requires an
identifier in shorthand syntax and permits computed keys on explicit
properties. [ObjectAgreement](specs/ObjectAgreement.antt) proves the
layout at every successful return of `parse_property` given a valid
cursor and preceding forest. The nested file proofs for both object
properties and class members require this invariant at the call and
identify the emitted rows when preserved. Restricting spread operands
to identifiers or swapping the type and initializer of a property
signature broke verification.

[PropertyGrammar](specs/PropertyGrammar.antt) distinguishes nine outcomes
for object literal properties. A spread requests an assignment in the
incoming context. A colon value or shorthand default enables `in`.
The accessor request clears both async and generator flags. Ordinary
methods keep the flags selected by the modifiers and star. The grammar
records the key attempt even if the name fails or a required colon is
missing. [PropertyCorrespondence](specs/PropertyCorrespondence.antt)
proves that the same child calls are required in both directions,
including the initializer exactly when a shorthand key is followed by
`=`. Disabling `in` in that initializer or transferring the async flag to
an accessor broke both translations. The initializer request uses the
recursive [assignment grammar](specs/AssignmentGrammar.antt).

All 12 returns of [`parse_property`](src/parser/expression.rt) require
[ObjectProperty](specs/PhraseResult.antt). Given the mark at entry,
the grammar derives a final state and result at depth limit 256 if and
only if the parser returns them, including errors. Answers other than
exhaustion persist at larger limits. A valid, fresh cursor with the
[phase-six budget](specs/DepthRoom.antt) excludes exhaustion. Requiring
the entry state in place of the returned state broke all 12 proofs.

Run `node oracle.mjs tree object-property ../bazel-bin/typescript/tree`
from this directory for 74 TS and TSX comparisons in loop initializers.
The group includes `π = b in c, ...u in v`, where the default permits
`in` and the spread inherits the outer restriction. The compiler builds
a getter without a body for `get [π]()` before the closing brace. This
comparison checks parsing alone.

The compiler visits fields missing from the public declarations.
The schema allows modifiers on static blocks and object assignments,
optional question and exclamation tokens on assignments, and an
optional initializer on a property signature. It also permits an
absent index result type. TypeScript accepts
`interface T { [key: string] }` without a syntactic diagnostic even
though the declared index result field is required.

[TypeOperandAgreement](specs/TypeOperandAgreement.antt) checks wildcard,
unknown, nullable and non-nullable layouts. [DocView](specs/DocView.antt)
proves that adjusting the physical start position transforms the
encoded subtree recursively. Identifiers keep their scanned starts.
[DocValueAgreement](specs/DocValueAgreement.antt) uses that transformation
inside a variadic type and checks the optional wrapper. [DocParameterAgreement](specs/DocParameterAgreement.antt)
allows an unnamed JSDoc parameter or a receiver identifier before its
type or namepath. The compiler visits a namepath as a leaf and excludes
it from `isTypeNode`. [DocFunctionAgreement](specs/DocFunctionAgreement.antt)
checks the parameter list followed by the optional return type.
Reversing those fields or moving identifier spans failed verification.

At `5329c6f65` the successful field proofs at their respective entry
points cover all 148 generated layouts. These comprise 30 statements,
29 expression kinds including template spans, 24 dedicated type nodes,
13 JSX kinds, nine binding and declaration kinds, six containers,
14 declaration children, 15 member kinds and eight JSDoc kinds.
A field proof at an entry point gives no guarantee that every
occurrence in a returned tree satisfies that proof.

The schema describes the flattened children that appear in the dump.
An absent array and an empty array both contribute zero rows. The
`modifiers` visit on `NamespaceExportDeclaration` has no public member
in the pinned declarations. The schema models it as an array of
`ModifierLike` nodes. An expression field constrains the root kind,
including a possible zero-width identifier in a recovered `throw`.
Field membership alone cannot distinguish every pair of children of
the same type. The grammar's tree actions and source positions carry
the additional constraints. The theorem covers successful outputs
and the stated paths. It does not characterize all compiler recovery
trees or imply that the two parsers accept the same files.

### Type-node field proofs

The pinned compiler places 24 kinds between `FirstTypeNode` (183) and
`LastTypeNode` (206). Each has a field derivation on a successful path
of [the Rattle type parser](src/parser/types.rt). The table identifies
where to find that derivation. A row counts a layout once even when
several productions can build it.

| Kinds | Rattle entry points | Proven fields |
| --- | --- | --- |
| 183, 197, 198 | `parse_return_type`, `parse_assertion`, `parse_base` | [Predicate name, optional asserts and type, grouped type and childless this](specs/TypeAgreement.antt) |
| 184, 187, 206 | `parse_reference` | [Entity names, ordered type arguments and import argument, optional attributes and qualifier](specs/ReferenceAgreement.antt) |
| 185, 186, 195 | `parse_type`, `type_expression` | [Function and constructor signatures and all four conditional branches](specs/TypeResult.antt) |
| 188 | `parse_type_body`, `parse_base` | [Member sequence on the ordinary object branch](specs/SignatureAgreement.antt) |
| 189, 196, 199, 200 | `parse_index_type`, `parse_infer`, `parse_operand` | [Array element, inferred parameter, operand of a type operator, object and index](specs/TypeOperandAgreement.antt) |
| 190, 191, 192, 203 | `parse_tuple`, `parse_tuple_type`, `parse_tuple_member` | [Ordered members, optional and rest types, spread, label, question and value](specs/TupleAgreement.antt) |
| 193, 194 | `parse_union`, `parse_intersection` | [Nonempty type lists with or without a leading separator](specs/UnionAgreement.antt) |
| 201 | `mapped_parameter`, `parse_mapped` | [Readonly modifier, parameter, remapped name, question modifier, value and trailing members](specs/MappedAgreement.antt) |
| 202 | `parse_base` | [Literal, including a negative number's unary expression](specs/LiteralAgreement.antt) |
| 204, 205 | `parse_template_type` | [Head, typed spans and resumed middle or final tail token](specs/TemplateTypeAgreement.antt) |

For a function type the compiler visits a modifier slot missing from
its declaration. The schema requires that slot to be empty. Constructor
types may carry `abstract`. For a tuple element written `T?`, the proof
uses the single child of the nullable result to establish the optional
type layout. It proves that changing the last row's kind preserves the
earlier rows, child index and span. Assigning the rest kind in that
Rattle update failed verification. Swapping the label and question
mark in the proposed child order also failed.

These proofs apply at different boundaries. When a rule finishes a node
from a saved mark, its span proof uses the mark at the start of the
production. An index suffix needs a preceding type. The type and tuple
results use `Grows [] a.nodes`, which says the existing rows encode a
forest. Object bodies and mapped types also use a valid source cursor
([Ready](specs/LoopSlots.antt)). The recursive type result retains
conditional branches, union and intersection structure, operands and
reference layouts. Some other atoms retain only their kind there. Their
detailed field proofs apply at their own rules. A theorem about every
nested type in a final file remains open. The 24-kind range excludes
keyword types, expression-with-type-arguments and JSDoc nodes also
recognized by `isTypeNode`. This count measures field proofs and gives
no completeness guarantee for accepted source strings.

[ExpressionStart](specs/ExpressionStart.antt) excludes EOF at the
start of any successful expression, including a committed arrow.
[SimpleFields](specs/SimpleFields.antt) uses that fact to recover the
recursive comma and assignment trees inside expression statements, even
in an unbraced body. It proves equality with the child in the public tree
by uniqueness of the forest encoding.

Paths through function and class expressions and other field roles
remain open. Language coverage
and contextual rescanning relative to TypeScript 5.9.3 remain separate
questions. Known compiler differences appear below. Use trusted inputs only.

## Reproduce

Use Linux x86-64 with AVX2. Follow the [parent build instructions](../README.md#build)
to bootstrap Rattle at `3237c1496bb7566637d2bacf51c67d8c984d4e56`. This run
reused the pinned bootstrap in a private build directory and used Ubuntu 24.04,
Bazel 9.3.1 and Node 18.19.1. From the repository root run

```sh
make -C rattle/typescript setup
make -C rattle/typescript check
make -C rattle/typescript corpus
taskset -c 9 make -C rattle/typescript bench
(cd rattle && bazel test //python:unit //python:rules)
make check
```

Choose an available CPU for `taskset`. If the bootstrap is elsewhere, export
`BAZEL_FLAGS="--override_module=rattle=/absolute/path/to/checkout/rattle"`
for Make and pass the same flag after `bazel test`. The last two commands
exercise the separate Python Rattle package and repository Rust/Lean checks.
The root pre-commit hook runs the latter. Use the TypeScript targets explicitly.

`setup` installs the locked npm dependencies without lifecycle scripts.
`check` checks the generated tables and contract inventory, builds all three
programs with O3 and fallback disabled, runs the Rattle unit tests and compares
the fixtures. `corpus` includes `check`. The executable targets depend on the
library proofs. To check the library alone or inspect one comparison, run

```sh
cd rattle
bazel build //typescript:seedbed_typescript
cd typescript
node generate.mjs --check
node coverage.mjs
../bazel-bin/typescript/tokens fixtures/pass/lexical.ts
node oracle.mjs tokens dump fixtures/pass/lexical.ts
../bazel-bin/typescript/tree fixtures/pass/element.tsx
node oracle.mjs tree dump fixtures/pass/element.tsx
node oracle.mjs tree fixtures/fail ../bazel-bin/typescript/tree
```

Use `../bazel-bin/typescript/tree FILE --syntax` for the additional checks.
It prints `ok` and exits with status 0 on success. A failure prints
`error CODE BYTE` for a file error or `issue START PRIORITY END` for a
later issue and exits with status 1. The end byte is exclusive. The file
suffix selects declaration mode and module restrictions. Without the
flag, the command still dumps the original tree.

`make check` in this directory runs the executable on 18 syntax cases.
To compare them and the matching [Rust and Lean fixtures](../../crates/seedbed_typescript/resources/checks/cases.tsv)
with TypeScript 6.0.3, use Node 26.13.1 and run these commands from the
repository root.

```sh
make ts-tools
make -C rattle/typescript syntax-reference
```

[syntax.mjs](syntax.mjs) checks parse errors before later diagnostics,
filters the latter to the seven registered codes, and compares UTF-8 byte
ranges and priorities. For tied ranges it visits the compiler tree in
preorder and takes the end of the first matching node. To separate the compiler and executable runs, save
the output of `node syntax.mjs --reference` and pipe that JSON into
`node syntax.mjs ../bazel-bin/typescript/tree --stdin` on the build host.
The scanner and tree comparisons continue to use TypeScript 5.9.3.

Run `node generate.mjs` there to regenerate `kind.rt`, `punctuation.rt`,
`unicode.rt`, the Unicode specification tables, and the keyword specification
and proofs. It also regenerates the operator, kind and statement field tables
and the closed compiler examples. The generator checks Unicode 15.1 identifier start and continuation
sets against TypeScript's predicates at every non-ASCII code point. This is a
finite comparison. The table construction itself is outside AnTT.

## Interfaces and syntax

- `tokenize(source)` returns a vector of raw tokens including trivia and EOF.
  Each stores a kind, a half-open byte range and a possible diagnostic code and
  offset. The token dumper prints `kind start end` even for malformed syntax.
  The [reconstruction proof](specs/Rebuild.antt) concatenates the slices
  selected by every returned span. The result is the original byte sequence,
  including trivia and bytes in tokens with a diagnostic. EOF adds no bytes.
- `parse(source, tsx)` scans on demand. A saved cursor records the lookahead
  token, trivia line breaks, preceding end, pending lexical error, arena length,
  recursion depth and expression context. Speculative parses can roll back.
  Rescans distinguish division and regex literals, templates and substitutions,
  generic angle brackets and shifts, and JSX tags, text and attribute strings.
- The recursive descent parser handles statements, modules, declarations,
  decorators, classes, binding patterns, expressions, generic and async arrows,
  and type syntax including mapped, conditional, inferred, import, indexed,
  tuple, predicate and template literal types. The implementations are in
  [src/parser](src/parser). This list describes implemented features. It makes
  no completeness claim about combinations, ambiguities or error recovery.
- `parse_checked(source, tsx)` runs `parse` and then `check(nodes, source.len())`.
  Syntax errors are detected while scanning and parsing. The final pass checks
  structural invariants. A failed structural check produces internal code 0.
- [File mode selection](examples/mode.rt) is shared by the tree dumper
  and benchmark. TSX uses the `.tsx` suffix, ignoring ASCII case.
  Declaration files have a case-sensitive `.d.mts` or `.d.cts` suffix
  or a basename containing `.d.` and ending in `.ts`. This includes
  `theme.d.css.ts`. These paths use the declaration entry points.
  File name handling belongs to the drivers outside the library proofs.
- Each postorder row is
  `kind start end first`. The subtree ending at row `i` occupies rows
  `first..=i`. Kinds are TypeScript SyntaxKind numbers. Failure prints
  `error code byte_offset` and exits 1. Both dumpers exit 2 for missing or
  unreadable input.

### Module context

The [ordinary parser](src/parser.rt) first tries the script grammar.
For a completed tree, [ExternalFile](specs/ExternalFile.antt) looks for
top-level module indicators or an `import.meta` property in the tree.
[AwaitTree](specs/AwaitTree.antt) distinguishes identifier roles and
computes which possible uses of `await` propagate from children to a
statement and then to the file. The compiler supplies the child exclusion
table. The statement and file tests can disagree for decorated functions.

[AwaitPlan](specs/AwaitPlan.antt) proves that a module with a propagated
use has a unique schedule. Each entry gives the end of the preceding
statement and a bit for the next statement. [AwaitCursor](specs/AwaitCursor.antt)
specifies when the scheduled pass enables await syntax, including runs
where the new statement crosses a boundary from the first tree.

When the script fails, [FileChoice](specs/FileChoice.antt) permits a
probe except after a depth error or an unterminated regular expression.
The probe recognizes additional operand starts after `await`, including
a slash or an exclamation mark. It can reach an export later in the file
without enabling module context globally. A successful probe with no
pending error can supply the schedule. The final pass restarts from byte
zero when the schedule is nonempty. An empty schedule retains the original
result unless the probe exhausted the depth budget.

[FileRules.Route](specs/FileRules.antt) requires the script derivation,
any required probe and the selected mode. [FileAgreement](specs/FileAgreement.antt)
proves uniqueness. [FileReplay](specs/FileReplay.antt) proves stability
across higher budgets for ordinary answers. Discarding an exhausted
probe in the implementation failed the route proof. Removing exhaustion
from the specification failed the replay proof. Declaration files skip
the probe and the scheduled pass.

## Differential results

[oracle.mjs](oracle.mjs) uses the official compiler independently at run time.
The raw scanner uses Latest, Standard and trivia enabled, including for TSX.
It leaves contextual rescanning to the parser. The comparison converts UTF-16
positions to UTF-8 byte offsets. It fills only scanner gaps at U+0085, U+2028
and U+2029 with explicit trivia so the token stream partitions the source.
Any other gap fails. Tree rows come from `createSourceFile`, `forEachChild`,
`getStart` and `end`. The negative oracle takes the first diagnostic of
`Program.getSyntacticDiagnostics` with no library or module resolution and
JSX preserved. The comparison requires matching rows, counts and exit status.

The [raw scanner](src/lexer.rt) treats the three bytes of U+FFFD at a
token boundary as a non-text marker extending to EOF. It reports 1490
at byte zero. Substituting the current offset broke the [lexeme
proof](specs/RawProof.antt). A malformed UTF-8 sequence can decode to the
same scalar but does not constitute a marker. The 17 marker cases include
neighboring code points, an escaped spelling, comments and quoted text.
Contextual scanning permits this character in a regular expression,
a template continuation or JSX text even when the raw scan sees a marker.
Ten further cases combine markers with identifier statements and earlier
scanner errors. Before both changes, the verified binary disagreed on 14
of the 27 first-diagnostic or tree comparisons.

For access expressions, [OptionalChain.Active](specs/OptionalChain.antt)
describes which receiver paths contain an optional marker. The backward
walk skips unrelated subtrees and decreases its row index on both kinds
of step. [AccessName](specs/AccessName.antt) combines this decision with
the current operator and the line break after a dot. The binary at
`6c0a795d` disagreed with the compiler on 32 of 72 direct optional access
cases with trivia, 38 of 72 line break and EOF cases, and 66 of 110
receiver cases. All 254 now match in the main suite. Reversing the line
break test or removing the tagged template exception broke the proofs.
Leaving the row index unchanged broke the termination proof.

The main suite includes 101 adjacent-root cases and 70 attribute
cases in TSX. [Prediction](specs/Prediction.antt) excludes a closing
slash before classifying a second opening angle. The 94 unary cases
exercise a separate [required operand](specs/UnaryRules.antt) rule.
For `x = +<1/>;` the parser starts JSX after the plus and reports
1003 at byte 6. Without the plus it reports 1109 at the angle.
There are also 112 cases for `in` in jump statements. Before the
context fix the binary matched 62 of them.

The 320 arrow cases exercise `await` and `yield` in parameter
defaults inside ordinary, async and generator functions. The binary
at `2fcd657d` matched 208. The [signature rule](specs/ArrowRules.antt)
now enters the arrow's own async context and clears the generator flag
for parameters. Generic parameters and return annotations use the outer
context. Restoring the outer generator flag too early broke two proofs.

[ArrowGrammar](specs/ArrowGrammar.antt) specifies the parenthesized
signature and the body after the arrow. Type parameters use the enclosing
context. The parameter list takes its own async flag, disables yield
and uses the enclosing await flag for decorators. A successful list
restores the outer flags for the return annotation. A failed child
ends the signature at its failing state.

A block permits `in` even inside a loop head. A concise expression
inherits the restriction and the caller's return annotation policy.
Only a successful body restores the outer context and closes node 220.
[ArrowCorrespondence](specs/ArrowCorrespondence.antt) proves both
directions, including the absence of a child on a missing opening brace.
The [Lean body rule](../../lean/Spec/TypeScript/Full/ConciseRun.lean)
sends every non-brace start to assignment parsing before the enclosing
arrow applies recovery. Here the grammar selects some diagnostics before
that call. Equivalence of the two recovery strategies remains open.

All three `arrow_signature` exits and all four `parse_arrow` exits
require [exact results](specs/PhraseResult.antt) for those productions.
The full state and result match a proposed answer exactly when the
grammar derives it at limit 256. Ordinary answers persist at larger
limits. The [depth proofs](specs/ExpressionBudget.antt) exclude
exhaustion under `Ready cap 1` for signatures and `Ready cap 6` for
bodies. The speculative decision to use an arrow remains separate.

The `arrow-statement` group checks 280 arrow bodies across TS and TSX.
Eighteen statement starters require an opening brace, including `throw`,
`while`, `enum` and a decorator. For `x => @d class {}`, the compiler
reports TS1005 at the decorator. Parentheses make `x => (@d class {})`
an expression body. The binary at `bcf82cc59` differed on 140 cases.
TypeScript 5.9.3 and 6.0.3 gave the same trees and first errors.

For `import` and `export` after the arrow, `needs_arrow_block` tests
for a declaration in the new function context. A static import leads
to TS1005. A dynamic import or `import.meta` remains an expression.
A bare `import` instead gives TS1109. The `arrow-module` group covers
224 cases. TypeScript 5.9.3 and 6.0.3 agreed on all of them. The binary
at `1cc185a7f` differed on 136.

The 188 conditional arrow cases compare ambiguous and definite heads,
async calls, assignment and nested conditional arms in both language modes.
The binary at `53bdd2c5` matched 116. For `x = c ? (a) : b => b;`, the
first colon belongs to the conditional. In `x = c ? (a) : b => b : z;`
it introduces a return type. The unit test `conditional_arrow_depth`
checks that one extra unary operator in a provisional body returns 2321.

The 82 `arrow-colon` fixtures compare TS and TSX against TypeScript 5.9.3.
Replaying the same inputs against 6.0.3 gave the same token rows, accepted
trees and first parse errors. The binary at `2fe4ce7b9` accepted 18 invalid
files and returned 26 wrong first diagnostics. All 82 matched at `ce48bfa41`.
For `p ? c ? async(x): y => await.foo : z;` the attempted async body
reports TS1109 at byte 28. [ArrowRecovery](specs/ArrowRecovery.antt) finds
the following colon across a member name, an optional empty call, an empty
pair of parentheses or the closing brace in `{return await}`. A closing
delimiter needs its own opening token in that body. The cursor stays at the
error. The assignment `await = n` can still belong to an ordinary arrow.

Recovery is bounded. In a separate set of twelve longer variants the
compiler rejected all twelve and Rattle accepted ten. Replace `await.foo`
above with `await.foo(x)`, `await.foo.bar`, `await.x[0]`, `await.x().y`,
`await()()`, `await().x`, `{return await;}`, `{return (await)}`,
`await?.(x)` or `await.x + 1` to reproduce those false acceptances.

Another 572 cases cover contextual single parameters, bare generator
yields, line breaks before arrows and JSDoc function return annotations.
A single parameter after `async` needs the arrow on the same line.
A parenthesized parameter list can span the break. The
[return-type guard](specs/ArrowReturn.antt) peels only parenthesized
types, stopping at the saved node count. It lets the parser reconsider
`x = c ? (a) : function(){};` as a conditional. Unwrapping an array
instead broke both the loop invariant and the return proof.

The `doc-clause` loop in [oracle.mjs](oracle.mjs) now includes all
seven annotations. The executable at `33c1c78e` disagreed on 12 of
the 24 additional cases. The [probe](specs/ArrowRules.antt) defers
a missing-arrow diagnostic at the opening brace while checking a
tentative block. The [choice](specs/ArrowChoice.antt) can then restore
the conditional or return the saved diagnostic. Exhausting the depth
budget still takes priority. This admits
`x = c ? (a) : () => function(){};` and fixes error offsets for
array and union annotations.

The 112 constructor and element-access cases cover both TS and TSX.
The binary at `fc954836` matched 68. With a line break between
`new A<T>` and `[x]()`, the [tail rule](specs/TailRules.antt) wraps
the instantiation, indexes it and then constructs the result. In
`class C { @new A<T>` followed on the next line by `[x]() {} }`,
the bracket instead starts a computed class key. Reversing the decorator
guard broke two AnTT obligations.

The 135 additional decorator and arrow cases include
`async function f(@await() x:T) {}` and `export function f(@await() x:T) {}`.
The former accepts a call and the latter requires diagnostic 1109.
[Parameter parsing](src/parser/declaration.rt) uses the enclosing await
context for decorators, including the export flag on a function, and
the inner function context for initializers. The [arrow probe](specs/ArrowLook.antt)
can rule out a tentative parameter list from the next tokens. A diagnostic
inside a speculative decorator survives only when the parser commits to
that path. Replacing the enclosing context with the inner one in the
specification broke both success and failure proofs.

The full differential run below is at `d76267a98`. Bazel executed the unit
test target and all 96 Rattle tests passed. The benchmark section records
the hashes of the executables used for these comparisons.

| Inputs | Accepted | Rejected | Raw tokens matched | Tree or first diagnostic matched |
| --- | ---: | ---: | ---: | ---: |
| Fixtures and generated cases | 11,802 | 9,817 | 21,619/21,619 | 21,619/21,619 |
| Original files | 353 | 0 | 353/353 | 353/353 |
| Invalid suffixes | 0 | 353 | 353/353 | 353/353 |
| Middle token deletions | 74 | 256 | 330/330 | 330/330 |
| Total | 12,229 | 10,426 | 22,655/22,655 | 22,655/22,655 |

The 38 object cases in `for` initializers test where an unparenthesized
`in` is allowed. A property initializer resets this restriction. Method
and accessor parameters inherit it. In `for (const x = { f(a = b in c) {} };;) {}`
the compiler reports 1005 at byte 25. The smoke comparison went from
20 to 38 matches when [parse_property](src/parser/expression.rt) stopped
resetting the flag before parsing a method. Restoring that reset failed
the [implementation proof](proofs/Signatures.antt).

The 66 yield cases cover the operand decision in generators. In
`function* f(){for (yield in obj) ;}` the `in` belongs to the loop.
[YieldAgreement](specs/YieldAgreement.antt) relates the actual expression
starter test to the compiler-derived token set, the line break flag and
lookahead for `import`. Changing the excluded token from kind 103 to 104
failed the proof. A separate set of 44 comparisons went from 22
mismatches at `76b54cca` to zero at `e6d5f116`.

The 74 escaped keyword cases distinguish keyword use from identifier names.
[KeywordEscape](specs/KeywordEscape.antt) characterizes a backslash in the
source span of a keyword. [Grammar](specs/Grammar.antt) gives an earlier
error or scanner diagnostic priority over 1260. Emitting an identifier
(kind 80) from a token with no scanner error preserves the previous error.
Changing that condition to kind 81 failed the emission proof. A separate
set of 36 comparisons went from 24 mismatches at `76b54cca` to zero at
`e6d5f116`. The raw scanner still returns the keyword kind for both uses.

The main set includes 63 exponentiation cases. They cover nested prefixes,
type constraints, assertion syntax, JSX and contextual `await`. Examples
include `!!x ** y`, `-<T>x ** y`, `<T>-x ** y`, `-<X/> ** y`,
`type T<A extends ~-x ** y> = A;`, `await++ ** y` and the accepted
`(await.x) ** y` and `++x ** !!y`. A separate comparison of 14 sources
in both dialects found eight erroneous acceptances and six incorrect
diagnostics at `ec7d1454`. All 28 comparisons matched at `76b54cca`.

[UnaryDecision](specs/UnaryDecision.antt) specifies the result of
`contextual_operand` on every parser state. The scanned successor satisfies
the compiler's same-line operand predicate whenever the helper returns
true outside a module retry. During reparse with an empty schedule, the
helper also accepts nine token kinds after `await`, even across a line
break. The [Lean rule](../../lean/Spec/TypeScript/Full/Rules/Unary.lean)
tests the enclosing await context or a same-line operand. The Rattle
helper is also used after `yield`, where the retry cannot apply.
Requiring a single scheduled item broke both directions. The operator
choice proof distinguishes the three unary keywords, six prefix tokens,
contextual `await`, a type assertion and the remaining inputs.
Reversing the TSX test for the assertion broke that proof.

[UnaryGrammar](specs/UnaryGrammar.antt) distinguishes a direct JSX
start, a left-hand side with an optional same-line update, a prefix
operator and a type assertion. A direct JSX start tests the following
token. For a nested operand, a TSX opening angle requests JSX unless a
closing slash follows. Prefix updates consume a left-hand side. Other
prefixes request a nested operand. Only the outer level checks whether
the left operand of `**` can start an update expression.
[UnaryCorrespondence](specs/UnaryCorrespondence.antt) preserves these
requests through both translations. Treating a nested operand as an
outer one or replacing TS17007 with TS17006 for a type assertion broke
both proofs. The type assertion requests the `typed` production.

All 14 returns of [`parse_unary`](src/parser/expression.rt) require
the [recursive grammar result](specs/PhraseResult.antt) for the actual
`outer` argument. At limit 256 a proposed state and result are derivable
if and only if the parser returns them. This includes errors and depth
exhaustion. Ordinary answers persist at larger limits. A valid, fresh
cursor with the phase-four budget excludes exhaustion. Fixing `outer`
to true in the contract broke all 14 proofs.

The main set includes 266 module context cases. Run them with
`node oracle.mjs tree module-await ../bazel-bin/typescript/tree`.
Before the module retry change, 224 of the original 228 matched. The verified build
matched those 228 and 38 additional cases, including `await /x/;` and
`await!x;` followed by an export, in both TS and TSX.

The main set includes 35 path-sensitive cases. Run them with
`node oracle.mjs tree file-modes ../bazel-bin/typescript/tree`.
The same source `await(); export {};` gives 1109 at byte 6 in an
ordinary file and a call in a declaration file.

The main set includes 96 JSDoc cases that can be run separately with
`node oracle.mjs tree doc-leading ../bazel-bin/typescript/tree`.
The original build matched 18 trees or first diagnostics. The new build
matched all 68 accepted and 28 rejected cases and all 96 raw scans.
After a spread the parameter parser skips one standalone line-leading
star. It keeps identifiers at their scanned positions. [DocAnchor](specs/DocAnchor.antt)
proves exactly which other rows change start, preserves previous rows
and keeps the forest structure. [DocValueDriver](specs/DocValueDriver.antt)
constructs the new derivation.

[DocValueGrammar](specs/DocValueGrammar.antt) reads a type or predicate
in JSDoc mode. It restores the outer mode even when that child fails.
For a spread the scanner determines the display position. Only rows with
a changed start need adjustment. The variadic node encloses the type and
an optional `=` adds a second wrapper around the result.
[DocValueCorrespondence](specs/DocValueCorrespondence.antt) proves both
translations and preserves the exact type requests. Replacing the
variadic node kind 319 with the optional kind 317 broke the wrapper proof.

[DocDecision](specs/DocDecision.antt) characterizes `starts_doc_parameter`
on every parser state. On scanner tokens the answer is yes exactly for
a type start or one of six additional tokens. Raising the token bound
after parenthesis lookahead from 166 to 167 broke the proof.
[DocParameterGrammar](specs/DocParameterGrammar.antt) requires a colon
after a `this` or `new` receiver. A module namepath can end immediately
before a comma, a closing brace or EOF. Horizontal space after a nonempty
path produces TS1005 at the end of the path.
[DocParameterCorrespondence](specs/DocParameterCorrespondence.antt)
preserves the recursive value request in both directions. Excluding
token 143 instead of 144 (`module`) from that request broke both proofs.

The [JSDoc parser contracts](src/parser/types.rt) require the
[grammar result](specs/PhraseResult.antt) on both returns of
`parse_doc_value` and all five returns of `parse_doc_parameter`.
At limit 256 the recursive grammar derives exactly the returned state
and result, including failures. Ordinary answers persist at larger limits.
A valid, fresh cursor with `Ready 256 3` rules out depth exhaustion.
All three returns of `parse_doc_path` require exact agreement with
`Module` and exclude depth exhaustion without a cursor or budget
assumption. The only possible error is TS1005 at the returned end byte.
Setting that offset to zero broke the diagnostic proof. Replacing the
output state with the input state in the three grammar contracts broke
all ten return proofs.

The 56 cases in `node oracle.mjs tree doc-optional ../bazel-bin/typescript/tree`
cover a line-leading star before the optional parameter marker. In the
Spark smoke comparison with TypeScript 5.9.3 the original parser matched
14 cases. At `fdb71e492` all 42 accepted and 14 rejected cases matched.
At `d76267a98` the scanner handles those stars throughout the parameter
type. The Spark smoke executable still matched all 56 optional and
96 spread cases. The following comparisons use unchanged TypeScript
5.9.3 reference trees and first diagnostics in both dialects.

| Run with `node oracle.mjs tree GROUP ../bazel-bin/typescript/tree` | Before | After |
| --- | --- | --- |
| `doc-path` | 10/44 at `774b75efc` | 44/44 at `e6d5f759e` |
| `doc-value` | 6/50 at `e6d5f759e` | 50/50 at `d76267a98` |

The verified Linux binaries at `d76267a98` also matched all four JSDoc
groups in the main suite, including both raw tokens and the tree or first
diagnostic. These cases are counted once in the table above.

The first group covers the token after `module`, namepath boundaries
and spaces. The second covers nested types, unions, predicates,
delimiters and repeated stars. In `type T = function(A |\n* B): void`
the identifier starts at byte 24 and the type reference at the star at
byte 22. The stored node starts at byte 24 and `compiler_start` returns 22.

The fixtures include TSX, 625 ordered binary-operator pairs in one file and
generated merge markers and lookalikes. They also cover both `break` and
`continue` with all 84 keywords as labels in scripts, async functions and
generators, plus private identifiers, numbers and line breaks in comments.
A further 40 numeric suffix cases exercise BigInt, scientific notation,
radix prefixes, separators and identifier escapes.
The prior implementation disagreed on three raw token streams and seven
diagnostics, including `1nn` and `1e+n`. Another 42 cases check escaped
identifier text after a numeric suffix. Twelve of these had different token
extents and diagnostics before accounting for the compiler’s handling of
braced escapes.
Thirty more cases exercise leading zeros. The earlier
implementation matched all token spans and missed eight first diagnostics.
After `f<T>`, the tests try every keyword and 31 other suffixes, including
adjacent and separated equals signs, dynamic imports, operators and regex
literals. The binary at `a2a7f3a0` disagreed on 30 of those 115 inputs.
The type argument cases pair each of 24 lists with a type reference and
a speculative call. The binary at `ef90ff91` accepted ten invalid files and
gave four incorrect diagnostics in that set.
Another 123 cases check `await` and `yield` in type references, calls, JSX,
heritage clauses and expressions in ordinary, async and generator functions.
Modifier cases exercise names, binding patterns, line breaks, bigint member
names and combinations with export, default and decorators.
The 44 function-type cases cover those modifier choices, decorators, binding
patterns and distinctions between signatures and parenthesized types.
The binary at `557e4e9a` disagreed with the compiler on 27 of them.
The 187 assertion cases try every keyword after `asserts` in a type alias
and a function return type, plus private identifiers, line breaks, comments
and the ambiguity between `asserts is T` and `asserts x is T`. The binary
at `c8f213aa` disagreed with the compiler on 131 of these inputs.
An additional 90 cases exercise `asserts` with indexed
access, conditional types, import types and template literal types after
`is`. The inputs include type aliases, declaration results and function types.
A further 94 tests put `await` or `yield` in the return predicate of a
method, declaration or function expression. They vary the enclosing context,
including exported declarations, and check assertion subjects. The binary
at `13ae12bb` disagreed with the compiler on 37 of these inputs.
The 66 bracket cases contrast index signatures with computed names in
interfaces, classes and type literals. The binary at `525b5621` disagreed
with the compiler on 42 of these inputs.
The 64 parameter-list cases cover both delimiter pairs, invalid element
starts, EOF, rest parameters, trailing commas, missing result types and
bad separators. The binary at `08afb8cf` disagreed on 43 of them.
The next 184 cases use every keyword as a plain and rest parameter.
They include private identifiers, decorated receivers, misplaced question
marks and default values. The binary at `2ef0bf8f` disagreed on 59 of them.
Fifteen further cases check repeated static modifiers and the ordering
of decorators before and after modifier groups. The binary at `33153204`
disagreed on six of those inputs.
Seventeen cases exercise grouped expressions, element access and
computed property names, including `in` in a for initializer. The binary
at `39b4129e` disagreed with the compiler on seven of these inputs.
The 448 destructuring cases use every keyword as an array target, rest
target, object shorthand, alias target and literal key. They also cover
holes, nested patterns, private identifiers and defaults containing `in`.
The binary at `30ecffda` disagreed on 159 of them.
The 145 variable cases compare declarations, later entries in the same list,
catch bindings and loop initializers. The binary at `925ab34c` disagreed with
the compiler on 38 of them.
The 42 cases for `let`, `using` and `await using` include expression uses,
invalid declaration starts and line breaks around contextual words. The
binary at `48539771` disagreed on 27 of them.
The 88 declaration-list cases vary the first and later occurrences of
`of`, newline termination, missing names and nested `in` expressions. The
binary at `a75825cc` disagreed on 47 of them.
The 162 loop cases combine declaration and expression initializers with
classic, `in`, `of` and `await` forms. They cover nested `in`, commas,
missing semicolons and invalid body starts. The binary at `fc235518`
disagreed on 60 of them.
The 30 tests for control conditions inside an outer loop initializer use
membership tests, sequences, groups, conditional expressions and missing
operands. The binary at `2db0ab14` disagreed on 25 of them.
The 93 switch cases compare empty and nested clauses, comma and membership
expressions, fallthrough, malformed headers, missing delimiters, and the
first error before or inside a clause. The binary at `cecaef03` disagreed
on 51 of them.
The 90 required-body cases test eleven invalid starts and four valid bodies
after each of six statement prefixes, including a label and an `else`.
The binary at `ac90067d` disagreed on 66 of them.
The 141 additional invalid starts distinguish files, blocks, namespaces,
switch clauses and required bodies. The binary at `ab4d221a` disagreed with
the compiler on 64 of them.
The 353 label and expression-statement cases include 82 keyword spellings
in script, required-body, async and generator contexts. They also cover
multiple labels, line breaks, missing terminators and non-identifier roots.
The binary at `b95d03d2` disagreed with the compiler on 54 of these.
Another 103 cases exercise the two remaining keyword labels, `import` and
`export`, and invalid followers in five statement contexts. The binary at
`bac12bc6` disagreed with the compiler on 63, including five label cases.
The 91 arrow probes cover expression and block bodies, incomplete arrows,
single identifiers, typed parameters and returns, generics, async line
breaks, and calls and parenthesized expressions after a rollback.
Another 47 TSX cases distinguish generic arrows from JSX. They include
`const` type parameters, `extends` attributes, missing arrows and JSX
text containing 300 repetitions of `keyof `. The binary at `64d9e660`
disagreed on 17. On the two deep cases it treated an attribute as a
type parameter default and reported 1488 from the speculative string.
Another 134 cases vary typed parameters, modifiers, optional parameters,
malformed signatures, following blocks and ordinary expressions that could
look like parameters. The binary at `eb99fef7` disagreed on 94 of them.
Another 94 cases vary comment and line boundaries near `async`, `await`
and `yield`, including private identifiers and names in constructor position.
The binary at `9bc09ddd` disagreed on 23 of them. A further 220 compare
member access, optional chains and other followers of generic expressions
and constructors. The binary at `9b89a6db` disagreed on 95 of them.

A further 274 test argument, array and object list starts, the scope of
`in` within `for` initializers, and decorators within those lists. The
binary at `13f81ffd` disagreed on 175. An at sign at the start of an object
member now gives 1136 before parsing another decorator. The depth test
keeps that malformed input and uses nested function parameters for the
recursive decorator path.

The method ending tests compare 210 combinations of headers, braced
bodies, separators, line breaks and malformed following tokens. The binary
at `2035a6c2` disagreed on 89 of them. A further 128 vary getter and setter
names, signatures, modifiers and bodies across object literals, classes,
interfaces and type literals. The binary at `72cef1ef` disagreed on 38 of
those. Seven class cases distinguish generator methods from properties,
constructors and accessors. Another 168 object methods vary the position
of `async` among other modifiers and test both `await;` and `await(x);`.
The binary at `fbfa5b48` disagreed on 60 of them.

The 294 function-name cases compare every keyword in declarations, default
exports and expressions. They also try omitted names, identifiers, private
names, literals and patterns with and without a generator star. The binary
at `a2897ab5` disagreed on 110 of them. A further 100 cases place `await`
and `yield` in type parameters, parameter defaults, return predicates and
function bodies. They passed at `6b0f5e9e` and guard the point at which
the parser applies the export flag.

The 274 type parameter cases test each keyword immediately after the opening
angle and after a comma. They also cover modifier sequences, line breaks,
missing names, end of file and active `await` and `yield` contexts. Before
the generic name change the parser disagreed on 150 of those cases.

The constraint comparison includes 105 inputs. The binary at `2335024b`
disagreed on 70. Parsing expression constraints and placing default types
first in traversal order resolved 68 of these. Decorated classes cover
the remaining two. The 81 decorator cases, including those two, exercise
assignment right operands and generic constraints with and without a
default. They try nested decorators, multiple modifiers, class expressions
and missing declarations. The binary at `ed54894a` disagreed on all 81.
Another 108 cases exercise a following bracket after twelve decorator forms,
with computed method names, fields and class expressions. The binary at
`0bd7df4d` disagreed on all 108. A further 55 cases compare brackets
after constructor expressions in ordinary and decorator positions. The
binary at `48020eff` disagreed on 21.

The 224 class and interface heritage cases include empty and repeated
clauses, object expressions, trailing commas, contextual identifiers and
invalid followers. The binary at `6834df9e` disagreed on 81.
Another 162 exercise generic bases, including calls, optional chains,
nested types, line breaks and malformed lists. The binary at `749ef16f`
disagreed on 39. In `class C extends A<T>[x] {}` the compiler expects
a comma at the bracket. A newline before the bracket permits indexing
the instantiated expression.

The 174 class member lookahead cases compare class declarations,
class expressions and classes with a preceding field. They cover
keywords as names, modifiers, line breaks, generators and invalid
member starts. The binary at `3b479288` disagreed on 78.
Another 109 cases exercise class modifiers, including repeated `static`,
same-line `const`, computed names, decorators and missing declarations.
The binary at `a7aeb265` disagreed on 75.
The 180 field cases combine declarations and initializers with five
enclosing contexts, including a class expression inside a `for` initializer.
The binary at `b6c32246` disagreed on 82.
The original 105 constructor and static block cases cover generic parameters,
malformed constructors, generator methods and the scope of `await`
and `yield` inside and after static blocks. The binary at `2f21cf5d`
disagreed on 56.
The expanded constructor group tests 47 forms in three class contexts
in both TS and TSX. Run `node oracle.mjs tree constructors ../bazel-bin/typescript/tree`
to compare all 282 separately. On the verified binaries at `1ff86084`
all token comparisons and all 204 trees and 78 first diagnostics matched.
[ConstructorName](specs/ConstructorName.antt) requires a quoted name to
[spell](specs/ConstructorText.antt) `constructor` after escapes and line
continuations, with `(` as the next significant token. The cases include
computed names, accessors, generic methods and fields. Changing the spelling
or accepting a brace in place of the parenthesis broke verification.
The 340 class header cases include every keyword as a possible name,
the ambiguous `implements` prefix, anonymous generics, and computed
names and decorators inside exported classes. The binary at `905c987f`
disagreed on 153.
The 480 enum cases cover every keyword as a possible name, computed and
literal keys, bad separators, truncated lists and member expressions inside
async functions and generators. The binary at `9810ec58` disagreed on 220.
The 68 `super` cases include 16 accepted forms and 52 syntax errors in
TS and TSX. At `1ff86084` the parser disagreed on 46. Outside constructor
mode the [grammar](specs/AtomStart.antt) requires a type argument probe
after `super` followed by `<`. A successful probe gives 2754 at the end
of `super`, a negative probe gives 1034 unless a lexical error takes
priority, and a failed probe propagates its diagnostic.
[SuperProof](specs/SuperProof.antt) derives agreement from the probe
result. The cases include trivia between `super` and the angle and
calls on properties of `super`.
The 413 meta-property cases exercise all keywords, private names,
missing names and ordinary private property access after a meta-property.
The binary at `50f288aa` disagreed on 40.
The 192 namespace and module cases cover ambient modules, dotted names,
missing blocks, nested statements and contextual names. The binary at
`b9f232d3` disagreed on 64. Removing `Intl` from the ambient namespace
in `lib.esnext.intl.d.ts` caught a regression in the first version of
this change. Another 14 cases now distinguish 1437 after `declare`,
1128 at an export and 1003 after decorators.
The 252 type member cases compare property, method, accessor and
index starts inside interfaces, type literals and mapped types. They
include malformed modifiers and line breaks inside comments.
The binary at `4a2fb1b9` disagreed on 88.
The 176 signature cases vary method, call, construct, index and
accessor syntax inside ordinary, async and generator functions. They
exercise parameter defaults, body scope, malformed return annotations
and a newline before an arrow. The binary at `97eae4c9` disagreed on 72.
Another 198 cases put modifiers before property and index signatures,
methods, accessors and the name `new`. They compare the effects of
a second static, a line break and an intervening decorator.
The binary at `f9b05d8c` disagreed on 54.
The 204 mapped-type cases vary signs, readonly, intervening comments,
name classes, remapping, optional markers, extra members and malformed
headers. The binary at `eade917d` disagreed on 69.
The 288 intrinsic cases compare direct alias values, qualified names,
parentheses, nested type arguments, property types, unions, defaults
and tuple entries. The binary at `1e6c4d90` disagreed on 216.
The 182 declaration follower cases distinguish declarations from
expressions, labels and missing terminators for `type`, `interface`,
`module`, `namespace` and `global`, including async and generator contexts.
A local smoke build at `4662532a` disagreed on 74.
Another 56 cases distinguish bare `declare` before a new statement
from calls, labels, assignments and arrows. A local smoke build at
`407f4094` disagreed on 12.
The 402 modifier and fallback tests compare declaration prefixes,
including sequences with line breaks and comments. A local smoke
build at `937ef88a` disagreed on 242. Another 150 cases compare
reserved modifier starts in lists, required bodies and switch clauses.
The 128 type declaration cases exercise decorated, ambient and default
exports with line breaks, reserved names, private names, missing names,
generic parameters and incomplete bodies. A local smoke build at
`3847698a` disagreed on 66.
Another 224 cases exercise `assert` and `with` lists in imports,
re-exports, import types and queries. A local smoke build at
`c7b1aaef` disagreed on 104, including the node kind for private keys
in type imports and the diagnostic for invalid keys. Another 34 cases
test the options object around the list, with and without `typeof`.
The 163 qualified-name cases cover ordinary references, type queries,
import type qualifiers and import aliases. A local smoke build at
`bc43cab0` disagreed on 82. Another 94 cases compare import types,
qualified references, type arguments and `typeof` queries. A local
smoke build at `9b0c3fb8` disagreed on both plain queries with `<<`.
The 180 required type cases distinguish keyword names, private names,
bare `function` and missing types at EOF. A local smoke build at
`443de601` disagreed on 126.
The 105 tuple element cases exercise rest, optional and nullable types
in ordinary and named elements. A local smoke build at `e4ad78a5`
disagreed on 40. Another 228 cases exercise tuple labels, list starts,
separators and incomplete tuples. A local smoke build at `d6f9b6a0`
disagreed on 49.
The 138 suffix cases test array types, indexed access, nullable suffixes
and the question mark in a conditional type. A local smoke build at
`2a60c9bf` disagreed on 38.
The 84 inference cases cover contextual, reserved, private and missing
names and ambiguous constraints. A local smoke build at `280e2e13`
disagreed on 47.
The 75 parameter cases cover function and constructor types as
constraints. The local smoke build at `ba0460ea` accepted 12 invalid
annotations. In `type T = T extends (x: A extends B ? Y : N) => T ? X : Y;`
the parameter type must stop before the second `extends`, giving 1005
at byte 25. Parenthesizing that type makes it valid.
Another 52 cases exercise generic constraints and defaults in those
positions, including a default after an expression constraint. A local
smoke build at `97d4e702` accepted 14 invalid signatures.
Another 52 exercise function and constructor type dispatch, abstract
modifiers across newlines, missing arrows, return predicates and invalid
parameters. The 153 constituent cases test unparenthesized function
and constructor types, leading operators, mixed precedence and gaps
between an operator and the next token.
The 133 conditional cases cover nesting in both branches, constrained
inference, missing delimiters, and line breaks before `extends`. In
`type T = infer R extends X ? ;` the question mark belongs to the
constraint as a nullable suffix.
The 66 sign cases vary the token before a legacy octal number and
the intervening whitespace or comments, including multibyte spaces.
A local smoke build at `56393b61` gave 33 wrong offsets.
The 92 grouped and receiver cases cover parenthesized types, `this`
predicates, missing children and closing delimiters across type aliases,
variable annotations, tuples and type arguments.
The 148 literal type cases include signed and unsigned numeric forms,
bigints, strings, template tokens, booleans, null and invalid tokens.
At `56393b61` a smoke build gave the wrong diagnostic offset in 16 of
these cases. They matched after the minus correction at `9d8c3eb2`.
The 104 rescanning cases cover star and question-mark types next to
initializers and delimiters. A smoke build at `5ef8e9f7` rejected 12
valid annotations because the scanner had combined the star and equals.
A further 150 JSDoc function cases vary predicates, receiver names,
rest and optional wrappers and the first token of a parameter. The 109
module namepath cases cover comments, line ends, horizontal spaces,
Unicode and punctuation. Smoke builds before the respective changes
disagreed on 84 parameter cases at `695ec848` and 60 namepaths at
`a90c5e9c`.
The 114 non-null cases combine repeated prefixes with successful and
failed child types, postfix chains, indexed accesses and arrays.
The 162 escape cases vary fixed-width and braced escapes, decimal escapes
and repeated errors across strings, template spans and literal types.
Of 220 tagged templates, 108 differed at `024e70e5`. Ignoring escape
errors could mask an unterminated template or a trailing backslash.
The parser now rescans an erroneous tagged token with escape checks off
and keeps the resulting diagnostic.

[TemplatePiece](specs/TemplatePiece.antt) computes the parser after one
fragment. Only an erroneous tagged token is rescanned. The new code and
diagnostic offset replace the old ones while the original kind and token
range determine the emitted row. A continuation starts with an ordinary
rescan from the closing brace. Tagged mode applies to that result.
The token and span equivalences give uniqueness for expression and type
templates. [The implementation](src/parser/context.rt) must return the
computed state. Turning off tagged mode in the retry broke this proof.

[ExpressionTemplateGrammar](specs/ExpressionTemplateGrammar.antt) separates
a single literal from a head followed by substitutions. Each substitution
requests a full sequence with `in` enabled, then restores the outer flag
even on failure. A successful child needs a closing brace. Each middle
span must advance the token start. The tail closes the last span and the
expression. [ExpressionTemplateCorrespondence](specs/ExpressionTemplateCorrespondence.antt)
preserves every sequence request in both translations. Disabling `in`
or dropping the last failed request broke both proofs.

The [template postconditions](src/parser/context.rt) require
[grammar agreement](specs/PhraseResult.antt) on all five returns of
`parse_template`. At depth limit 256 the grammar derives exactly the
returned state and result. Ordinary answers persist at larger limits.
A valid, fresh cursor with the phase-zero budget excludes depth exhaustion.
The `template_value` contract also identifies the intermediate sequence
result before restoring the outer flag. Its sufficient budget is phase
six at the start of the sequence. Leaving `in` enabled on return broke
the helper proof. Requiring tagged mode in the grammar for both modes
broke all five template return proofs.

The 121 literal-type cases distinguish plain backticks from template
spans. At `cf9d776a` the local smoke build disagreed with the compiler
on 72. Plain backticks in a type accept invalid escapes and retain
diagnostics for a missing ending. A template with substitutions still
checks the escapes.
The 108 missing-brace cases cover template types and assignments.
Before the shared diagnostic rule, 15 results differed at `09f9e246`.
For a missing right brace, an error inside a later token loses priority
to the missing delimiter. A diagnostic at that same byte or an unfinished
block comment takes precedence.
The 240 substitution cases include `in` operators inside ordinary and
tagged templates in loop headers. At `33a5ef0a` a local smoke build
disagreed on 176 because the outer restriction on `in` leaked inside.
The 292 JSX string cases include both delimiters and trivia after
the equals sign. Of these, 56 were false accepts at `a70c8219`.
A further 163 JSX expression cases at `5ca0f723` cover spread attributes,
children and attribute values. The verified build matched all 163,
up from 137 at `273145b5`. Another 298 cases exercise JSX names,
including `this`, private names, hyphens and dotted members. The version
at `9d46777e` disagreed on 96. A further 98 negative cases cover escapes
and malformed names. The suite also includes 66 dotted and namespace paths,
153 attribute initializers and 216 Unicode whitespace cases. The JSX
text cases test 216 node starts and 196 errors, conflict markers and
unfinished tags. For 216 unfinished child expressions the binary at
`f78e7b45` disagreed with the compiler on every first diagnostic.
The binary at `52a60f3a` matched all 216.

The suite also covers 380 closing-tag comparisons and 96 valid generic
JSX forms. It includes the 224 generic-tag recovery cases described below.

The 72 module specifier tests cover repeated `as` and the role of
`type` before names, aliases and private identifiers. The 144 binding
tests distinguish import targets from exports and from property names
in four function contexts. Another 85 lists check separators, trailing
commas, aliases and malformed entries. For module sources, 166 tests
distinguish a single string from expressions such as `x,y`. They cover
external aliases and both forms of re-export. The 104 attribute tests
include line breaks before `with` and `assert`. Another 72 tests exercise
strict qualified names and `require` references. The 73 phase cases
include `import defer from "m"` and `import defer x from "m"`. The
126 namespace imports and 96 whole import declarations check the local
name, phase choice, source, attributes and terminator together.

The import grammar follows the pinned TypeScript 5.9.3 rule for attributes.
For example, after `import "m"` or `import {x} from "m"`, a newline before
`with { type: "json" };` ends the import. The compiler reports TS1005 at
byte 16 or 25 respectively. TypeScript 6.0.3 attaches those attributes to
the import. Both versions still reject a re-export with the same newline.

The table includes 84 namespace exports, 117 export expressions and
lists, and 246 declaration cases. The latter cover decorator placement,
line breaks in default exports, repeated static modifiers and `defer`
in declaration lookahead. On the first version of these 246 cases the
previous declaration loop differed on 154. The final set varies whitespace
before the default expression as well as inside it.

The 210 regular expression cases include escaped slashes, unclosed
character classes, Unicode flags, all four line terminators and EOF.
The oracle checks syntax and spans, so even repeated flags can pass.
Another 144 cases check escapes in ordinary and private identifiers,
including an incomplete braced escape at the end of a name. Another 40
cases put rejected escapes immediately after keywords, Unicode names,
private names and earlier valid escapes. Another 136 exercise keyword
lookup with escapes. Before the fix, 16 of the first 120 differed in raw
token kind even though the property-access trees agreed. For example
TypeScript 5.9.3 scans `\u0069x\u{66}` as `if`. After a previous escape it
drops the run before a braced escape, while a fixed escape retains it.

Valid files in `fixtures/pass` exercise
139 of the 142 kinds from FirstNode through SourceFile. The coverage guard
excludes MissingDeclaration, SyntheticExpression and ImportTypeAssertionContainer.
Counting visited kinds cannot measure grammar alternatives.

The corpus contains every `.ts` or `.tsx` under the installed TypeScript
`lib` (102 files) and RxJS 7.8.2 `src` (251 files). The latter two test groups
reuse those files. One appends a separator and rotates through the failing TS
fixtures. The other removes the middle nontrivia scanner token, choosing the
later one for an even count. There was no such token in 23 files. The first
deletion run matched 278/330 tree comparisons. The 52 differences were all
diagnostic codes or offsets and informed the fixes. These are regression
results on known examples. TSX coverage comes from fixtures.

A wider comparison used 37,670 distinct `.ts` and `.tsx` files from local
projects outside `node_modules`, each under 400 KB. The smoke build matched
the tree or first diagnostic on 37,669. TypeScript rejected 9 of them. The
other file is an MPEG transport stream named `test.ts`. These files are not
part of the repository, so the comparison cannot be repeated from it.
Another 49,325 distinct files under `node_modules` all matched. One of them
first ended with no output or exit status and matched when run again.

## Proof scope

[CompilerExamples](specs/CompilerExamples.antt) contains 47 closed
examples generated from the pinned compiler. Forty-one accepted inputs include
nested blocks, siblings, jumps and variable statements. For `var` and `var;`,
[VariableExample](specs/VariableExample.antt) forces the variable branch of the
compiler dispatch, constructs a derivation and uses determinism to identify
the result. The syntax oracle accepts both empty declaration lists. Extending
the list span over the semicolon in `var;` failed the output equality proof.
Four more cases use `var[]` and `var{}` with and without a semicolon.
They check the binding pattern and declaration rows inside the list.
[LiteralExample](specs/LiteralExample.antt) covers `true`, `false`, `null`,
`this`, `0` and `7` with both statement endings. The numeric examples derive
the scanner's decimal, fraction, exponent and suffix decisions.
[LiteralRun](specs/LiteralRun.antt) constructs the expression derivation
through the primary, unary, precedence, assignment and sequence rules.
[InfixExample](specs/InfixExample.antt) checks `0+1`, `7*2`, `false+1`
and `0*true` with and without a semicolon. It verifies the operator and
operand positions in the encoded tree, including their child indices.
[WordExamples](specs/WordExamples.antt) checks keyword spans at successive
byte offsets in inputs such as `break;continue;return`. Shortening the
expected end of `return;` by one byte failed its proof. Six rejected inputs have unmatched delimiters
at the start or after a statement prefix. Each theorem checks the raw
tokens including EOF and all node rows or the first diagnostic against
the compiler literals in both dialects. [Examples](specs/Examples.antt)
proves that the pure evaluations produce those answers and that every
result satisfying the contracts of `tokenize`, `parse` and `parse_checked`
agrees. Changing a token kind, node end and diagnostic offset failed
three proof obligations. The generator and the oracle projection are
outside the proof. These examples exercise a small grammar fragment.

The [per-function inventory](CONTRACTS.md) separates explicit totality from
postconditions. The coverage check requires `#[total]` on every production
function in the library. Rattle checks the obligations against the bodies,
including `parse`, `parse_checked` and both error and success paths. Some
contracts require valid arguments. In particular every call to `leave` proves
the depth is positive. The public entry points have no such preconditions.
The IO drivers are outside this termination claim.

[Invariants.antt](proofs/Invariants.antt) and the generated
[recursive measures](proofs/Invariants/Termination.antt) give loop invariants
and measures. Regenerate the latter with `node termination.mjs`. For the 98
mutually recursive productions the measure is `14 * (256 - depth) + rank` in
natural numbers, with subtraction truncated at zero. A successful entry
consumes one unit of the depth budget. Other calls in the cycle must decrease
the rank, which ranges from 0 to 13. The compiler checks every decrease.
The contracts preserve depth on success. Declining a speculative parse
restores the checkpoint. A rejected depth entry leaves the parser unchanged
and returns 2321 at the current token start, even when that token has a
scanner error. [Pending](specs/File.antt) gives depth exhaustion priority
over an earlier lexical error at the file boundary. This matters when an
unfinished speculative path would have discarded that error on rollback.
When a non-text marker competes with a pending error, the earlier error
wins a tie at byte zero. A pending error at a later byte yields to 1490.
Reversing the offset test broke the file proofs. Other failures still
yield to the pending error. Error 2321 propagates out of speculative type
arguments, ambiguous arrow signatures and function-type binding lookahead.
The binding probe also restores the checkpoint on this exit. This proves
how the three probes handle an incoming depth error.

[Budget.Frame](specs/Budget.antt) bounds every strict increase in depth
by a parameter `cap`. Calls starting above the cap cannot increase depth
further. [Grammar](specs/Grammar.antt) specializes this invariant to 256
for the implementation and proves composition, preservation of an initial
bound and extension to any larger cap. Previously the bound only applied
when entry depth was within the cap. A transition from 3 to 4 then met
the condition at cap 2 but failed it at cap 3. Restoring that condition
broke `frame-extend`. The lemma transports the frame alone.

[ExpressionRules](specs/ExpressionRules.antt) specifies comma sequences
and groups at any depth cap. [Expressions](specs/Expressions.antt) selects
256 for the parser. The coverage check follows this public import and
requires the original declaration. [ExpressionReplay](specs/ExpressionReplay.antt)
preserves the input, output and result at every larger cap. It covers
every local alternative including a failed operand, a stalled iteration
and a failed closing delimiter. Reversing the budget comparison broke
the proof.

[Replay.Lift](specs/Replay.antt) specifies one step of the larger-budget
proof. A result is ordinary if it does not signal depth exhaustion.
An ordinary derivation at the lower cap must give a derivation for the
same goal at the higher cap. Every child needed there must have been
needed before and have an ordinary result. The latter condition makes
it possible to repeat the step recursively. [ExpressionReplay.lift](specs/ExpressionReplay.antt)
proves this for `seq`, including a missing first operand and failure
after a comma. Replacing the operand exclusion of 2321 with 1005 broke
the missing-operand proof.

[CallReplay](specs/CallReplay.antt) composes this condition for individual
calls, pairs and calls that depend on a premise. [TemplateReplay](specs/TemplateReplay.antt)
applies it to `template`. The induction retains every earlier substitution
and its sequence call, even if the last substitution fails. Omitting
the earlier calls on that path broke the proof. The [replay inventory](CONTRACTS.md#replay-at-larger-depth-budgets)
tracks all 54 local steps separately from agreement at the same cap.

[Derivations](specs/Derivations.antt) defines the whole recursive grammar at a parameterized
depth cap. [Links](specs/Links.antt) uses that same relation at 256 for the parser.
[RunReplay.run](specs/RunReplay.antt) proves by structural induction that an ordinary run
at any cap is a run at every greater or equal cap. The goal fixes the arguments, final state
and result, including diagnostics. Each child comes from the earlier run and the local step
proves it ordinary before recursion. Reversing the cap comparison broke this proof.
The two directions of visit coverage are `trace` and `forward`.
A [visit](specs/Induction.antt) follows a particular child of a grammar
derivation. That child may be a failed speculative call. Replaying a
call at a larger limit preserves every visited goal, including its inputs,
output and status. Every replayed visit has a matching original visit.
For an ordinary root this rules out hidden depth failures throughout
the derivation.

The [local proof](specs/Replay.antt) records which original child
requirement justifies each replayed child. For each original requirement
it gives a replayed one mapping back to that exact witness. This equality
matters because two requirements for the same goal can select different
subtrees. [StatementReplay](specs/StatementReplay.antt) uses the uniqueness
of proofs of a natural number inequality when the depth limit changes.
Omitting the equality from the recursive step broke `forward`.

[PassProduction](specs/PassProduction.antt) covers the completed prefix
and the final failed or stalled statement, if present. Each ordinary
statement carries the visit proofs above. The `stages` contracts on
`parse` and `parse_checked` give [these guarantees](specs/RouteProduction.antt)
for the preview, optional await probe and final pass. An ordinary
public result implies that all those passes were ordinary. Even when
the parser discards a trial tree the proof keeps that pass's own entry
state. Substituting the preview state for the probe state failed the proof.
These results concern the linked grammar calls recorded by
[Derivations](specs/Derivations.antt). They do not model compiled machine
instructions, stack consumption or allocation failure.

[PredictionReplay](specs/PredictionReplay.antt) transports a function-type
lookahead answer to every larger cap. It retains a binding attempt even
when that attempt fails and the probe answers false. Its failure must
have a code other than 2321. Substituting an empty call list for the
failed binding broke the proof. The lemma covers the lookahead and its
obligation. Replaying the binding itself is a separate step.

[EntryReplay](specs/EntryReplay.antt) proves that an ordinary
[TypeEntry](specs/TypeEntry.antt) derivation starts strictly below its cap.
Changing the exhausted branch to require strict overflow broke this step.
Dispatch, missing-type rejection, root and span constraints and restoration
of the async and generator flags survive extension. These are local entry
contracts. A recursive type derivation also needs the chosen body.

[ArgumentReplay](specs/ArgumentReplay.antt) covers `type-arguments`
and `probe`. It preserves each completed item, a failed last type,
the split opener and the decision to commit or restore parser state.
A failed attempt that returns false must carry its ordinary type-argument
call into the larger budget. Dropping that call broke the rollback proof.

[AnnotationReplay](specs/AnnotationReplay.antt) proves the step for
`annotation`, preserving the conditional-type flag and whether this
is a return annotation. It also transports assertions and alias values.
Forcing conditional types on broke agreement. Treating a failed predicate
type as unconditionally ordinary broke replay.

[DocReplay](specs/DocReplay.antt) covers `doc-value` and `doc-parameter`.
The JSDoc function type retains earlier parameters when a later one
fails, including rest markers, receivers and optional wrappers.
A module path skips the ordinary value call. Requiring it on that
branch broke replay.

[TupleReplay](specs/TupleReplay.antt) transports tuple types and mapped
parameters. This includes the optional node rewrite, the constraint after
`in`, and the type calls from every element before a failure. A rest
element can fail, so claiming it always succeeded broke the proof.

[TypeFormReplay](specs/TypeFormReplay.antt) transports parenthesized
and nullable types, `this` predicates, arrays and indexed access.
Only the indexed form needs an inner type call. Adding that obligation
to the array branch broke the proof.

[ItemReplay](specs/ItemReplay.antt) transports groups, arguments,
array elements and object properties. This preserves holes and
distinguishes property calls from expression calls, including spread
operands. Keeping only the last failed item lost the earlier calls and
broke the list proof.

[PrimaryReplay](specs/PrimaryReplay.antt) preserves every ordinary
primary expression alternative. The depth checks on `new` and class
expressions still permit the same recursive calls. Dropping decorator
context from the constructor chain broke replay.

[TailReplay](specs/TailReplay.antt) transports calls, constructors and
tagged templates. It retains the distinction between forced type
arguments in heritage clauses and speculative ones. Constructor
arguments require an opening parenthesis. Replacing the guarded calls
on failure with a single unconditional call broke replay.

[ChainReplay](specs/ChainReplay.antt) proves the step for `chain`.
Induction over completed suffixes keeps the original primary, each
member access, index, non-null assertion and invocation. The final
decision to stop may itself require a speculative call. Omitting that
decision broke replay even when every earlier suffix was preserved.

[HeritageReplay](specs/HeritageReplay.antt) transports completed and
failed `extends` and `implements` clauses. A base only needs another
type-argument call when it has no instantiation node yet and the next
token is `<`. Removing the token test broke replay.

[UnaryReplay](specs/UnaryReplay.antt) proves the step for `unary-in`.
Recursive operands disable the outer exponentiation check.
It preserves TSX and left-hand-side dispatch, type assertions, updates,
recursive operands and the exponentiation diagnostic. An operand failure
still depends on the type parsed in an assertion. Dropping the calls
from its operator broke replay.

[BinaryReplay](specs/BinaryReplay.antt) covers `precedence` and
`rejected-infix`. It keeps the operator scan, precedence threshold,
casts, successful prefix and recursive right operand. Retaining only
the prefix on failure lost the rejected operand and broke replay.

[ModifierReplay](specs/ModifierReplay.antt) covers `decoration`,
`modifiers` and `summary`. It keeps each phase, the static marker,
the flags and the recursive decorator calls. An empty call list for
a successful modifier summary broke the proof.

[PropertyReplay](specs/PropertyReplay.antt) covers `initialize` and
`property-name`, including a computed name whose expression fails.
An initializer only invokes the operand parser after `=`. Making this
call unconditional broke replay.

[BindingReplay](specs/BindingReplay.antt) covers every phase of
`destructure`, from opening the pattern through selecting a binding
and parsing its default. On an object binding a nested target can fail
after a successful key. Losing that key call broke replay.

[ParameterReplay](specs/ParameterReplay.antt) covers `parameter`.
It preserves modifier rejection on `this`, binding selection for
named parameters, the annotation mode and the default. Forgetting
the annotation call before a failed default broke replay.

[ParameterListReplay](specs/ParameterListReplay.antt) covers `parameters`
for both parentheses and brackets and transports index signatures.
Keeping a completed prefix without the call for a rejected parameter
broke replay.

[ConstraintReplay](specs/ConstraintReplay.antt) transports a type
parameter's constraint and default, including the expression fallback.
It retains the temporary node list, the restored outer list and the
append result. Losing the unary operand before a failed exponent
broke replay.

[GenericReplay](specs/GenericReplay.antt) covers `type-parameters`.
It preserves modifier lookahead, names, constraints, defaults and the
first error. Replacing the list's calls with its completed prefix on
a constraint or default error broke replay.

[CallableReplay](specs/CallableReplay.antt) transports function and
constructor types, including a failed arrow or return type. It keeps
the destructuring derivation inside the function probe. In the case
where lookahead rejects a binding, removing the evidence that the
failure was ordinary broke replay.

[HeaderReplay](specs/HeaderReplay.antt) transports method and function headers. Parameters
see the selected async and generator flags. Return annotations see the restored outer
context, including the export adjustment. All three child calls survive replay.

[ArrowReplay](specs/ArrowReplay.antt) preserves both the signature and the arrow
decision. A speculative signature failure can roll back only with evidence that its
code differs from 2321. Replacing the rejected signature call with an empty set
of child calls failed verification.

[VariableReplay](specs/VariableReplay.antt) transports declarations and lists,
including the loop-specific restrictions on definite assignment and `in`.
Dropping the rejected binding after a successfully parsed prefix broke the
list proof.

[LoopReplay](specs/LoopReplay.antt) transports classic, `in`, `of` and awaited
loop headers. It preserves the `no_in` setting and guards for absent expressions.
Requiring an update expression even at a closing parenthesis broke the proof.

[JumpReplay](specs/JumpReplay.antt) distinguishes operand and declaration
errors from later semicolon errors. A failed operand needs the outer evidence
excluding 2321. Substituting the success proof there failed verification.

[OutcomeReplay.room](specs/OutcomeReplay.antt) derives strict space below the
original statement limit from any result other than 2321. Statement entry,
jump dispatch and declaration prediction use that same evidence at larger limits.
Moving exhaustion past equality failed verification.

[ConditionReplay](specs/ConditionReplay.antt) transports parenthesized tests,
`catch` bindings, switch discriminants and case labels. A `default` label
requires no expression call. Removing the variable call from a bound `catch`
failed verification.

[ChoiceReplay](specs/ChoiceReplay.antt) preserves statement dispatch. Its
case split keeps each child goal, including the distinction between static
imports and expressions. [StatementForms](specs/StatementForms.antt) fixes the
same fourteen statement forms for all budgets.

[DerivationReplay.derive](specs/DerivationReplay.antt) transports all 51 constructors
of the recursive statement relation, including expressions, blocks and switch
clauses. The dispatch case uses the original depth bound for all six guarded
branches. Replacing it with the larger bound broke the block branch.

[StatementReplay](specs/StatementReplay.antt) connects expressions, required
bodies, statement dispatch, block prefixes and complete blocks to their child
goals. Every requested child of the replayed branch has an ordinary derivation
obligation in the original branch. The proof failed when given only the
larger limit's evidence for that obligation.

[FlowReplay](specs/FlowReplay.antt) connects control flow, iteration, handlers,
switches, cases and individual clauses to their child goals. These proofs use
the same transported statement derivation. Dropping the final block from the
`finally` path failed verification.

[ChainGrammar](specs/ChainGrammar.antt) starts with a
[primary expression](specs/PrimaryGrammar.antt). Each successful suffix must
advance the token start to extend the prefix. The grammar records failed
suffixes and the TS1128 progress check separately. A normal stop retains the
last type argument decision, even at a delimiter where the parser can return
immediately. A heritage clause wraps the result in an expression with type
arguments. [ChainCorrespondence](specs/ChainCorrespondence.antt) translates
both ways, including errors and depth exhaustion.

All ten exits of [parse_chain](src/parser/expression.rt) require
[PhraseResult.Chain](specs/PhraseResult.antt). The result and state at
depth bound 256 agree exactly with a grammar expansion in the supplied
constructor, heritage and decorator modes. Ordinary results persist at
larger limits. `Ready cap 3 a` suffices to rule out exhaustion. The
`parse_left` wrapper fixes the first two modes to false and retains the
third. Fixing constructor mode to false on `parse_chain` itself broke all
ten return proofs.

The `chain-context` comparison exercises 312 TS and TSX files, including
calls and element access in loop heads, `super` type argument recovery,
private names, new expressions, tagged templates, decorators and class
heritage. The scanner comparison includes the rejected files.

[Grouped expressions and lists](specs/CollectionGrammar.antt) distinguish
argument lists from arrays. An omitted element is a zero-width row at
the previous end. A comma in that position in a call gives TS1135.
Parentheses and argument lists allow `in` and restore the enclosing mode
before checking the closing token. Passing the outer mode to a grouped
sequence broke both proofs.

The `empty-index` group covers 80 TS and TSX files. In `a?.[/**/];`, TS1011
points just after `[`, at byte 4. The closer starts at byte 8. The earlier
binary pointed to the closer in 42 cases with trivia. Restoring that offset
broke the [empty-index return proof](proofs/Atoms.antt). The controls include
unclosed comments and the different interpretation of `new A<T>[ ];`.

[TailGrammar](specs/TailGrammar.antt) requires a type argument list after
`<` in a heritage clause and uses a speculative parse otherwise. A constructor
requests argument children only at `(` and then stops. Ordinary calls continue.
[RequestAgreement](specs/RequestAgreement.antt) proves equivalence of the
child requirements under this guard. Dropping the constructor's arguments,
forcing the type list outside heritage clauses, treating a `super` probe as
heritage or clearing decorator mode in a nested constructor failed verification.

The compiler's first syntactic diagnostic can differ from the first raw
parse diagnostic. For `f<T>?.#x;` TypeScript reports TS18030 at byte 6 first
in the raw list. The syntactic list starts with TS1477 at byte 1.
For `super<,>();` the corresponding pair is TS1110 at 6 and TS2754 at 5.
The Rattle file oracle uses the syntactic order for TypeScript. Lean's
`followingProperty` excludes an optional private name and requires a complete
property after a dot. The Rattle grammar uses the token after `?.` and
the dot itself. The two predicates differ on both `f<T>?.#x;` and `f<T>.`.

[AssignmentGrammar](specs/AssignmentGrammar.antt) covers all twelve
outcomes of `operand-in`. A yield operand enables return annotations.
The middle arm of a conditional disables them for an uncertain arrow
and admits `in`. Only a successful arm restores the saved `no_in` flag
before testing for a colon. The other arm inherits the caller's mode.
[AssignmentCorrespondence](specs/AssignmentCorrespondence.antt) preserves
the exact child requests in both directions. Even a plain operand retains
the unsuccessful arrow trial followed by the precedence parse.

All twelve returns of [parse_expr](src/parser/expression.rt) require
[PhraseResult.Assignment](specs/PhraseResult.antt). This includes the fast
name path and failure of the second depth check on that path. At the actual
limit of 256 the proposed state and result equal the returned pair exactly
when the grammar derives them. Ordinary answers persist at larger limits.
`Ready cap 6 a` suffices to exclude exhaustion. Fixing the return annotation
mode to false in the contract failed all twelve proofs.

The `assignment-context` group has 66 TS and TSX cases. In a generator,
`c ? yield*(a): b => b;` needs another colon after the arrow body.
Replacing `yield*` with `k=` lets the parser reconsider the arrow and use
the existing colon. In `for (x = c ? y in p : z in q);`, the first `in`
belongs to the middle arm and the second introduces the loop's expression.
The compiler comparisons include first diagnostics for malformed arms,
missing operands, invalid targets and bare yields across line breaks.

[ArrowTrialResult](specs/ArrowTrialResult.antt) checks all eight exits
from `try_arrow`. Its grammar determines the final state and answer,
including rollback and errors. A clear answer is stable at larger limits.
One phase of room at entry suffices because the head advances before
the recursive body starts. Dropping the speculative body, allowing rollback
after TS2321 or preferring a saved TS1005 to TS2321 broke the proof.
Changing the yield operand mode or disabling `in` in the middle arm broke
the assignment correspondence.

[AssignmentReplay](specs/AssignmentReplay.antt) transports yields, arrow
probes, assignment targets, both arms of conditionals and the expression or
block body of an arrow. Omitting the true arm of a conditional from the
required calls failed verification.

[NamespaceReplay](specs/NamespaceReplay.antt) transports dotted namespaces,
ambient module endings and statement bodies, including rejection after a prefix.
Removing the recursive call after a dot failed verification.

[MethodReplay](specs/MethodReplay.antt) connects function and method headers
to bodies, overload endings and errors. A method requires a block derivation
only at an opening brace. Making that call unconditional failed verification.

[ObjectReplay](specs/ObjectReplay.antt) transports spreads, accessors,
methods, shorthand and ordinary object properties. The shorthand initializer
requires an equals sign. Making its operand call unconditional failed verification.

[ElementReplay](specs/ElementReplay.antt) transports class field annotations,
initializers and decorated expressions. Its `preserved` lemma proves that
substituting an earlier diagnostic cannot mask a modifier depth error. Adding
2321 to the replaceable codes broke the lemma.

[MemberReplay](specs/MemberReplay.antt) preserves class member choices, including
static blocks, index signatures, constructors, accessors, methods and fields.
Keeping only the modifier call for a static block failed verification.

[ClassReplay](specs/ClassReplay.antt) connects type parameters, heritage
clauses and member sequences for class expressions and declarations. Losing
the calls from a rejected heritage clause failed verification.

[SourceReplay](specs/SourceReplay.antt) transports module specifiers, attribute
lists and import type options. The proof retains the failing expression after
a valid attribute key. Keeping only the preceding attributes failed verification.

[ModuleBindings](specs/ModuleBindings.antt) factors out qualified names,
specifiers, import clauses and export bindings. None of these productions
descends into an expression or changes the depth. Their derivations can be
shared across limits.

[ModuleReplay](specs/ModuleReplay.antt) transports imports, aliases, local
exports, reexports and export assignments. Omitting the rejected operand of
an export assignment failed verification.

[EnumReplay](specs/EnumReplay.antt) transports enum member names, initializers,
separators and the context restored at the closing brace. Removing a successfully
parsed key when the initializer failed broke the proof.

[TypeMemberReplay](specs/TypeMemberReplay.antt) transports type signatures,
accessor bodies, properties and member lists for object types and interfaces.
Keeping the prefix alone on a rejected member failed verification.

[TypeDeclarationReplay](specs/TypeDeclarationReplay.antt) carries mapped keys, remapping and value
annotations through the remaining type members. Type aliases retain their generic parameters and
right-hand side. Interfaces retain both the heritage list and the body, including a failed member.

[DispatchReplay](specs/DispatchReplay.antt) preserves the modifier summary and the chosen declaration.
It transports the type and enum derivations inline and retains the calls to the selected module,
function, class or variable rules. Dropping the calls after a type declaration's modifiers broke replay.

[JsxTokens](specs/JsxTokens.antt) isolates the depth-independent JSX rules. These include escaped
and qualified names, quoted attributes, text runs, closing tag comparisons and the decision between
the child diagnostic and a missing closing tag. Elements and their recursive calls stay in the JSX grammar.

[JsxReplay](specs/JsxReplay.antt) carries nested expressions, generic tags, attribute lists and
children through both kinds of closing tag. A child depth error survives the missing-tag rule.
A failed type argument list can trigger the alternative diagnostic for TS1005 before a name
or TS1110 before a comma, subject to the following tokens and remaining text.
Changing the protected child code to 1005 broke both the diagnostic and replay proofs.

[ReferenceReplay](specs/ReferenceReplay.antt) transports named types and import type expressions.
It retains the option list, type arguments and each lookahead guard for qualified primitives,
assertion signatures and JSDoc functions. Omitting successful type arguments broke replay.

[AtomicReplay](specs/AtomicReplay.antt) transports the guarded alternatives for a type atom.
Template substitutions keep every type call including the last one on an error. Each leading
`!` keeps its nested type derivation. Dropping that continuation broke the proof.

[OperandReplay](specs/OperandReplay.antt) transports prefix operators, indexed access and `infer`.
For an ambiguous `extends`, the parser can restore the old cursor after reading the bound.
Dropping the successful call to the constraint body on that path broke replay.

[SeparatedReplay](specs/SeparatedReplay.antt) lifts a member proof to the whole separated list,
including a leading separator, a failed last member and a stalled separator. It allows the old
and new member relations to have different call lists. Removing the rejected member broke the proof.

[UnionReplay](specs/UnionReplay.antt) applies the separated list proof twice, first to intersections
and then to unions. It transports both type entry and constraint bodies through function probes,
call signatures and conditional types. Removing the failed false branch broke the conditional proof.

[FileReplay](specs/FileReplay.antt) transports a complete file across budgets, including an error
after a successful prefix, a stalled statement, a pending lexical diagnostic and rejection by the tree
check. An ordinary output implies the underlying parse did not exhaust its budget. Changing the code
protected from pending lexical errors from 2321 to 1005 broke that implication.

[FileBudget.Stable](specs/FileBudget.antt) is a postcondition on both public entry points.
A settled result is a derivation whose output is a tree or a diagnostic other than 2321.
`Finite` means that some natural depth limit admits a settled result. When the parser
returns an ordinary output, equality with that output is equivalent to `Finite` for
any proposed answer. The proof replays both derivations at the sum of their limits,
then applies file agreement there. The same equivalence holds for the full grammar
at each particular limit of at least 256, including competing depth errors.

At every cap up to 256 each settled result equals the parser result. In particular a
returned 2321 excludes any settled result at 128, the half-budget test, and at every
other cap through 256. A higher budget may admit an ordinary result on such an input.
Using only the first derivation’s limit broke the comparison proof. Lowering the
replay threshold to 128 broke the proof for larger limits.

[Depth.linked](specs/Depth.antt) proves a family of forced exhaustion
results. Suppose the current token is a clean opening brace at byte
`i`, there is no pending diagnostic, and `n` more consecutive opening
brace bytes follow it. If the starting depth plus `n` is 256, every
statement run fails at byte `i + n` with code 2321, depth 256 and no
pending error. The proof derives the exact next token from the raw
scanner specification, excludes leading trivia, and inducts on the
remaining budget. A completed inner statement would contradict the
induction hypothesis. Moving the diagnostic forward by one byte broke
both base cases. The theorem covers both statement modes.

Both public parsers have an `exhaustion` postcondition. Every byte
string starting with 257 consecutive opening braces gives diagnostic
2321 at byte 256 in TS and TSX. [Depth.forced](specs/Depth.antt)
rules out any completed statement, successful file, stalled loop or
earlier lexical error on that prefix. [Depth.checked](specs/Depth.antt)
shows that the check pass cannot change this result. The boundary test
also accepts 256 balanced blocks.
The proof of rejection allows arbitrary trailing bytes.

[FunctionalAt](specs/FunctionalAt.antt) defines agreement with every run at a given cap.
[SequenceAt](specs/SequenceAt.antt) and [BlocksAt](specs/BlocksAt.antt) reduce a disagreement to one
between operands or statements at that same cap. Mixing arbitrary block runs with statement runs
at 256 broke the block proof. Selecting the comma constructors through the fixed import still
typechecked, so that import alone cannot test the budget of the operand relation.

The induction now takes one arbitrary natural depth limit, including zero, for all 54
goals. Fixing the recursive type step to 256 broke the induction at the `typed` case.

[Induction.agreement](specs/Induction.antt) combines local agreement
proofs by structural induction on the runs in [Links](specs/Links.antt).
`Visit` follows a required child of that exact derivation. In
[Contract](specs/ObligationsAt.antt), `false` gives the premise and `true`
the conclusion. The `automatic` lemma discharges the premise in every
case, including both sequence modes. Restoring even one open premise
for chains made this lemma fail. Thus `resolve` applies to every run.
On a complete rule the conclusion compares the entire parser state
and result against any run from the same input. A partial list instead
has to work with any legal continuation.

The [agreement inventory](CONTRACTS.md#agreement-of-recursive-calls)
lists the constructors with induction steps, outstanding premises and
trivial conclusions. The two sequence modes share one constructor.
These counts are separate from functions, rule contracts and tests.
Marking assignment as proved without a corresponding induction step
failed verification.

[BodyAt](specs/BodyAt.antt) handles the cycle between required
bodies and labelled statements. A misplaced token selects a diagnostic
or a restricted expression depending on the keyword and available depth.
A label parses a body after the colon. The proof compares the full
sequence with `in` enabled, restores the outer mode and distinguishes
labels, standalone `declare`, missing separators and ordinary statements.
Disabling `in` on the label path broke the proof.

[CompositionAt.bind](specs/CompositionAt.antt) composes two agreement
proofs for consecutive operations. Failure of the first skips the
second. Success fixes the intermediate parser state for both runs.
Conditions use this result twice, for the opening parenthesis, the
sequence with `in` enabled and the closing parenthesis in the original
context. Letting a successful first call end the composition with an
error broke the proof.

[Phrases](specs/Phrases.antt) defines a second grammar for parenthesized
control conditions. Its primitives are a required token, an expression
call, sequencing and a scope allowing `in`. A failed call propagates its
state. Only success restores the outer flag before checking `)`.
[PhraseGrammar](specs/PhraseGrammar.antt) proves both translations between
the grammar tree and the parser derivation at every depth bound.
The [condition contract](src/parser/statement.rt) says that a proposed
final parser and result equal the actual pair if and only if the
grammar derives that pair. This includes a missing opener, a failing
expression and a missing closer. Leaving `in` enabled after the expression
broke both translations. Requiring `]` in the implementation broke the
[return proof](proofs/Control.antt).

[ImportGrammar](specs/ImportGrammar.antt) takes the clause start immediately
after `import`. [ModuleLookahead](specs/ModuleLookahead.antt) distinguishes
`type` and `defer` modifiers from default names. A default name without a
deferred phase starts an alias unless a comma or `from` follows.
[ImportClauseGrammar](specs/ImportClauseGrammar.antt) closes the clause
before testing for `from`. A namespace import needs a strict identifier.
[SpecifierGrammar](specs/SpecifierGrammar.antt) distinguishes the exported
name from the local name in a brace list.

[AliasGrammar](specs/AliasGrammar.antt) reads a qualified name or an
external reference. Only `require` followed by `(` takes the external path.
[QualifiedGrammar](specs/QualifiedGrammar.antt) checks the line break
before a private name after a dot. [ModuleSourceGrammar](specs/ModuleSourceGrammar.antt)
requires an expression tree for an unquoted argument even if the closing
parenthesis fails. The alias and ordinary source rules preserve the failed
expression requests too.

[ImportCorrespondence](specs/ImportCorrespondence.antt) proves both translations
at any depth limit. The [six returns](proofs/Modules.antt) of `parse_import`
require [PhraseResult.Import](specs/PhraseResult.antt). A proposed state
and result must equal the actual pair exactly when the grammar derives
them, including on failure. An ordinary result persists at larger limits.
`Ready cap 6 a` suffices to rule out depth exhaustion. Changing the phase
test from `defer` to `type` or discarding the alias child requests failed
both translations.

[ExportGrammar](specs/ExportGrammar.antt) distinguishes assignments,
`export as namespace`, local lists and re-exports. The assignment and list
paths enable `await`. The namespace path keeps the caller's context.
[ExportBindingGrammar](specs/ExportBindingGrammar.antt) starts the namespace
node at the star after an optional `type`. A star export requires `from`
but leaves that keyword for the enclosing declaration.

[ExportCorrespondence](specs/ExportCorrespondence.antt) preserves the
assignment or module source requests on success and failure. It restores
the outer await context only after a successful terminator. Restoring it
on failure or omitting the failed assignment request broke both proofs.
All eight [return proofs](proofs/Modules.antt) require
[PhraseResult.Export](specs/PhraseResult.antt) at the implementation's
limit of 256. The proof gives the same result at every larger limit for
an ordinary answer and excludes exhaustion under `Ready cap 6 a`.

[ActionResult.Expansions](specs/ActionResult.antt) supplies the chosen
grammar body and its child trees for every call visited in an accepted
statement series. [PhraseGrammar.select](specs/PhraseGrammar.antt) covers
all 54 goal constructors with 55 rules. The two modes of `seq` select
different rules. The other constructors are
`condition`, `required`, `control`, `prefix`,
`block`, `expression`, `jump`, `handler`, `iteration`, `cases`, `clause`,
`selection`, `statement`, `variable-statement`, `variables`,
`binding-variable`, `initialize`, `annotation`, `property-name`,
`destructure`, `declaration`, `namespace-body`, `decoration`, `summary`,
`modifiers`, `decorated-class`, `function`, `method`, `class`, `class-member`,
`field`, `arrow-signature`, `arrow-probe`, `arrow`, `precedence`, `rejected-infix`,
`type-arguments`, `type-parameters`, `parameter`, `parameters`, `doc-value`,
`doc-parameter`, `template`, `unary-in`, `property`, `probe`, `operand-in`, `chain`,
`jsx-element`, `import-statement`, `export-statement`, `typed` and `constraint-body`.
There is no default rule. Adding a goal now requires an explicit selection.
The grammar still carries type-entry conditions at some sites, including
casts and type arguments. This count covers the recursive goals of the
Rattle parser. Function contracts, compiler coverage and the Rust/Lean
alternatives and later checks have separate inventories.

[FileGrammar](specs/FileGrammar.antt) reads a file in source order. Each
non-EOF step expands the top-level statement at the active await context
and supplies a grammar tree for every requested child. A successful step
must advance the token start to continue. Otherwise the file stops with
TS1128 or the current token error. The series records a failed statement's
diagnostic. File reporting may give a stored diagnostic precedence over
it. EOF closes the file around the statements and the EOF node.

An ordinary file has statement evidence for the initial pass, a retry
when required and the final result under the chosen await schedule.
This includes the failed statement that triggered a retry. The parser
can reuse a previous result when the schedule is empty. A declaration
file starts directly with an empty schedule. Both the attempts and the
final result require TypeScript mode even in TSX.
[FileCorrespondence](specs/FileCorrespondence.antt) proves both directions
at every depth for raw and structurally checked results in both file modes.
The comparison retains the existing token, scheduling, diagnostic and
structural check rules.

[FileContract.Verified](specs/FileContract.antt) is a postcondition on
`parse`, `parse_checked`, `parse_declaration_file` and
`parse_declaration_file_checked`. A proposed result equals the actual
one exactly when the corresponding file grammar derives it at limit
256. This covers diagnostics as well as successful trees. An ordinary
result persists at all larger limits and is the unique ordinary result
across finite limits. An exhaustion result excludes any ordinary result
at a smaller limit. With at least seven plus eight times the byte length
in available depth, the grammar rules out exhaustion. The checked
entries include tree structure checks. Later syntax checks are separate.

[ExpressionStatement](specs/ExpressionStatement.antt) reads the expression
with `in` enabled. After success, it restores the outer flag before
checking for a label or a statement terminator. For example, `x: y;`
requires a statement after the colon. The [contract](src/parser/statement.rt)
characterizes the final state and result on all six returns. Its second
equivalence says a successful result has a LabeledStatement root exactly
when the grammar derives the identifier, colon and required body at
those positions. The error cases keep the original sequence or body
failure, subject to the statement diagnostic rules. A bare name before
a missing terminator uses a separate rule for `declare` and the
[invalid-name cases](specs/InvalidNameAgreement.antt).

[JumpGrammar](specs/JumpGrammar.antt) separates the operand from the
terminator. A same-line `throw` requires an expression even before `;`.
A newline after `throw` creates an identifier with both ends at the end
of the keyword. A label after `break` or `continue` and an expression
after `return` require a same-line token that permits a continuation.
The [jump contract](proofs/Jumps.antt) covers all nine returns, including
a failed operand and a failed terminator. The expression subtree must
derive the exact intermediate state and step used by the terminator.
The statement dispatcher checks the keyword. As in the helper itself,
a direct call on any token outside the four operand-taking keywords
uses the debugger production.

[HandlerGrammar](specs/HandlerGrammar.antt) requires a protected block
followed by a catch clause, a finally block or both. An opening parenthesis
after `catch` commits to a binding. The header records the variable parser's
own diagnostic even when an earlier missing identifier wins. The
[parse_try contract](proofs/Control.antt) gives an equivalence on all
seven returns. For a valid cursor, a well-formed preceding forest and
the statement's opening mark, a successful call also builds exactly the
[specified tree](specs/HandlerFields.antt). A catch clause contains the
optional declaration and its block. A finally block belongs directly to
the try statement.

One difference from [the Lean rule](../../lean/Spec/TypeScript/Full/TryRun.lean)
is visible in `try{}catch{}/*`. Lean's `controlCheck` can return the lexical
error on lookahead after the catch. Rattle finishes the try statement
and leaves the unterminated comment for the enclosing file. Both file
and rule boundaries matter when comparing error results.

[IterationGrammar](specs/IterationGrammar.antt) covers the 13 returns of
[parse_for](proofs/Loops.antt). [ForHead](specs/ForHead.antt) distinguishes
a declaration from an expression by looking at the source. It disables
`in` in the initializer. The right side of `of` requires one assignment
expression, while `in` permits a comma sequence. After `for await`, only
`of` is a valid separator. Changing either of these rules broke the
agreement proofs.

[ForRefusal](specs/ForRefusal.antt) keeps the failed child and its own
diagnostic. An earlier missing expression can win through the closing
parenthesis. A body error is returned unchanged. The `for-header` oracle
group compares 44 prefixes with eight endings in TS and TSX. For example,
in `for //comment` the missing expression starts at byte 3.

[IterationResult](specs/PhraseGrammar.antt) equates each state and result
with its grammar derivation. Given a valid cursor, forest prefix, entry
mark and `for` keyword, success identifies the loop kind and uniquely
determines the [classic](specs/LoopAction.antt) or
[in and of](specs/EachAction.antt) fields at any depth budget.

[CaseGrammar](specs/CaseGrammar.antt) describes the completed list of
switch clauses and the open clause separately. A `case` label reads a
comma sequence with `in` enabled, then restores the outer flag before
the colon. A `default` label proceeds directly to the colon. The
[agreement proof](specs/CaseAgreement.antt) preserves a failed sequence
as well as the child calls on success. Each appended statement advances
the cursor. A clause closes only at a token in the switch statement
list's stop set, which includes EOF during error recovery.

[SwitchGrammar](specs/SwitchGrammar.antt) distinguishes a missing
label from an invalid statement inside a clause. A missing label uses
TS1130. An invalid statement uses TS1005 for `catch` and `finally`
and TS1129 otherwise, subject to the token's lexical diagnostic. A
failure to advance at either level uses TS1128. An unclosed switch
keeps its completed clauses and reports the missing brace at EOF.
The [parse_switch contract](proofs/Switch.antt) identifies the final
state and result in both directions on all 11 returns. Starting with
a valid cursor, forest prefix and opening mark, a successful call
builds the discriminant followed by exactly one case block.

[CommaGrammar](specs/CommaGrammar.antt) uses the source-order plan from
[SequenceAt](specs/SequenceAt.antt) for a completed sequence. Each operand
requires its assignment call, including an operand that failed. The
`prepend` proof turns a tree of completed prefixes into a first operand
and a tail. In reverse, `finish` accumulates a left-associated tree,
checking the comma, progress and the original start of each binary node.
Moving that start to the last comma broke both translations. The
[parse_sequence contract](src/parser/expression.rt) covers all four
returns, including a failed progress check.

The `condition-sequences` group exercises 50 TS and TSX cases in the main
suite. The `condition-eof` group adds 502 comparisons, including six
previous differences with trailing trivia. If the condition fails in
`if`, `while` or `with`, recovery may also find a missing statement at
the preceding token end. For `if (   `, the missing primary expression
already reports TS1109 at byte 4. A switch or trailing do-while
condition needs no following statement and keeps its condition error.

The `catch-binding` group covers 192 cases in both dialects. With
`try{}catch(   `, TS1003 points to byte 11 immediately after `(`.
Previously, trailing whitespace or a comment at EOF changed the first
diagnostic on 84 of those inputs. [The catch rule](specs/ConditionRules.antt)
keeps the original failed declarator as a child. It reports a missing
identifier at the opening parenthesis end when TS1003 or TS1010
would point later and the binding starts at EOF or an unterminated
comment. A real closing parenthesis still gets its own position.
`binding-depth` proves that this selection preserves TS2321 in both
directions, for [replay](specs/ConditionReplay.antt) and the
[termination proof](specs/HandlerDriver.antt).

The `condition-opener` group covers 120 cases in both dialects.
[The opening rule](specs/Phrases.antt) distinguishes a missing
parenthesis from a missing expression at EOF. With just `switch`,
TS1005 wins the tie. For `switch /*π*/`, the expression would start at
byte 6, before the missing opener's diagnostic. The parser chooses
TS1109 at byte 6. The same rule handles an unterminated comment with
a later TS1010. [ConditionRules.opening-error](specs/ConditionRules.antt)
implements this selection in the operational grammar. Its equivalence
to the independent priority rule is checked in both directions.

[StatementRules.pretest](specs/StatementRules.antt) specifies the
selection for EOF and unterminated comment lookahead. A missing type
can tie at the same byte as the missing expression. The priority proof
shows that only TS1110 can lose a tie and no adjustment moves the
diagnostic later. For a missing type at EOF with trailing trivia,
`if (a as /*bad` reports TS1109 at byte 8. This includes adjacent
comments like `if (a as/*bad` where the comment starts at the end of
the keyword. With no trailing trivia, `if (a as` keeps TS1110. The raw
child call keeps its original result for replay at greater depth.
Allowing a depth error to lose to TS1109 broke both the depth theorem
and the replay proof.

After a complete header, a label, `do` or `else`, a required statement
can be missing. The parser still calls the statement rule. On a failure
at EOF or an unterminated block comment, [StatementRules.absent](specs/StatementRules.antt)
selects TS1109 at the preceding token end if TS1010 or TS1109 points
later. The replay proof retains the raw child error. `absent-earlier`
proves a changed error is strictly earlier and `absent-depth` proves
depth exhaustion is preserved in both directions. The `required-eof`
group compares 288 TS and TSX cases including comments and valid bodies.

At the start of an optional statement or after a bare name, an
unterminated block comment keeps TS1010 at the end of the comment.
[StatementForms.statement-report](specs/StatementForms.antt) distinguishes
a missing expression on entry from a failed operand in `x + /*bad`.
The original child result remains available for replay. The depth
theorem rules out replacing TS2321. The `statement-comment` group
compares 516 cases across TS and TSX.

An unterminated block comment cannot begin the optional operand of
`return` or the label of `break` or `continue`. At a function or method
signature, a missing body also gives priority to the comment error.
The `trailing-comment` group compares 656 cases, including closed
comments, unterminated strings and required operands of `throw`.

[Lexeme.Flag](specs/Lexeme.antt) also accounts for a line break
inside the last comment when the scanner reports an error. For
`throw /*π\nΩ` with a literal newline, the compiler reports TS1010
at the end of the comment. Without the newline, the missing operand
comes first. [LookProof](specs/LookProof.antt) proves that a fresh
scan and selection from the raw token stream give the same token
and line flag, including when scanning restarts after a prefix.
The `comment-line` group checks the compiler scanner's flag directly
and compares 144 parser results in TS and TSX. It covers CR, LF,
CRLF, U+2028 and U+2029, with U+0085, vertical tab, form feed and
an empty separator as controls.

[RequiredGrammar](specs/RequiredGrammar.antt) specifies the statement
after a header or label. The ordinary alternative requires a child
statement even when it fails. Its `Winner` relation compares the missing
expression with the raw child error. An otherwise misplaced modifier can
start an expression statement, subject to the depth bound. Other invalid
starts use TS1005 for `catch`, `finally` and `=>`, TS1109 elsewhere, with
scanner errors taking precedence. The [required_statement contract](src/parser/statement.rt)
proves both directions for every final state and result, including the
depth refusal and all six return paths.

For `if(a) /*open`, the compiler reports the missing body before the
unterminated comment. This ordering differs from the Rust and Lean
lexical error path. Lean's `missingExpressionReply` recovers a miss
at the incoming position but propagates a scanner failure.

[ControlGrammar](specs/ControlGrammar.antt) separates the condition
before a body from the test after a `do` body. The first form requires
a condition and a statement. Its tail takes `else` exactly when the
head is `if` and that token follows the body. The second form requires
a statement, `while`, a condition and an optional semicolon. Failure
of a leading condition retains the child's original error alongside
the priority rule for a missing body. Failure of a trailing condition
passes its error through unchanged. [The parser contract](src/parser/statement.rt)
requires equivalence to this grammar for all seven returns, including
the exact enclosing node and final state on success.

For `do`, the pending condition can produce a missing expression even
when the body failed or the `while` keyword is absent. In `do{} /*bad`,
TS1109 at byte 4 wins over the later scanner error. In `do x as`, TS1110
wins at byte 7 unless trivia follows. [ControlGrammar.Winner](specs/ControlGrammar.antt)
specifies the priority independently of the parser. The proof keeps
the raw failed statement call and checks that the diagnostic for a
failed body of `if`, `while` or `with` stays unchanged.
The `do-recovery` group compares 808 cases in TS and TSX.

For `if`, the contract also proves equivalence to
[IfStatement](specs/PhraseGrammar.antt) on every proposed success.
The condition and first body must have child trees. At the end of that
body either the next token is not `else` and the node closes there, or
the grammar consumes `else`, requires the second body tree and closes
after it. In `if (a) if (b) x(); else y();` the inner statement cannot
stop before `else`. The reverse proof reconstructs the parser derivation
from those child trees and the chosen end.

[FlowProof](specs/FlowProof.antt) composes the header, body and
remaining tokens for `if`, `while`, `with` and `do`. Only `do` enters
the body without a condition and requires a later `while` and test.
Only `if` can take an `else` branch. Allowing that branch for `do`
broke the proof that the two continuations are disjoint.

[HandlerProof](specs/HandlerProof.antt) composes the protected block,
the optional catch binding and handler, and the optional final block.
After the protected block, the missing-handler diagnostic requires
both `catch` and `finally` to be absent. Removing the second test
broke agreement at a `finally` token.

[CommaProof](specs/CommaProof.antt) compares two continuations of a
comma-separated list. It covers the closing delimiter, a final element
without a comma, an element error, a stalled separator and a subsequent
element. Allowing a comma to continue the list without strict progress
broke the proof that a stall excludes continuation.
[PatternProof](specs/PatternProof.antt) uses that result for array and
object binding targets. A prefix such as `{a,` may extend further.
The comparison needs agreement on the elements of the completed run.

[BindingProof](specs/BindingProof.antt) supplies the induction step
for all four parts of destructuring. A partial list takes a continuation.
A selected target retains agreement for the property name and the
nested binding whenever they were parsed. This rules out competing
failures before an initializer. The element and completed target
conclusions compare the entire state and result. Allowing shorthand
whenever the colon is absent, even for an unbindable key, broke the
proof that shorthand and renaming are disjoint.

[VariableProof](specs/VariableProof.antt) distinguishes literal and
computed property names and checks the sequence inside brackets.
An initializer takes an assignment exactly after an equals sign.
For each variable, a private name fails before binding. Otherwise
the target precedes a possible definite assignment assertion, type
annotation and initializer. When the assertion is forbidden, requiring
only the current token to stay unchanged broke agreement on the state.

[VariableListProof](specs/VariableListProof.antt) handles the
`await using` header and the two-token lookahead for an omitted list.
A binding start takes precedence over a line break. Removing this
priority broke the proof that stopping excludes another item. Each
completed list restores the outer `in` mode. A variable statement also
checks its explicit or implicit terminator.

[ReturnProof](specs/ReturnProof.antt) follows an optional colon into
either an ordinary type or a return annotation. A contextual name
followed on the same line by `is` selects a predicate. A one-way
implication would allow the ordinary type branch at the same token.
The same comparison applies between the spread and optional markers
of a JSDoc parameter value.

[ArgumentsAt](specs/ArgumentsAt.antt) shows that the lookahead
through opening parentheses has a unique stopping token. A minus sign
then requires a numeric or bigint literal. This decides whether to
continue a type argument list and helps distinguish invalid JSDoc
parameters from receivers and values. The proof checks splitting
`<<` before the opening angle. Preserving just the token on the
path without a split broke the state comparison.

[ProbeProof](specs/ProbeProof.antt) compares speculative type arguments
in heritage and expression contexts. It checks the following token,
including lookahead after `import`. Exhaustion propagates. An ordinary
rejection restores the full state before the attempt. Restoring just
the previous end offset broke agreement.

[InfixDecision](specs/InfixDecision.antt) combines the compiler's
binary token set with its rank, the line restriction for `as` and
`satisfies` and the closing tag test. In TSX a slash immediately after
`<` can start a closing tag. A block comment does not count.
The [decision proof](specs/InfixDecisionProof.antt) covers stopping
after a rescan, skipping the cast keyword and emitting a binary operator.
A right operand may take exactly the levels above the current one,
plus its own level for `**`. This determines the minimum uniquely.
The parser's `next_min` and the tree proof use the same condition.

[InfixGrammar](specs/InfixGrammar.antt) shares one advancing prefix
between successful and rejected binary expressions. A successful unary
operand starts the prefix. Each cast or binary node extends it only
after the next token start advances. The stopping state keeps the
rescanned operator and releases one level of depth.

The seven failure cases cover depth exhaustion, a rejected unary
operand, adjacent JSX roots, a rejected type or right operand, and
two stalled extensions. TS2657 points at the first root. A stalled
extension reports the current token error or TS1128. Its child has
already succeeded, even for a stalled binary pair. The
[correspondence](specs/InfixCorrespondence.antt) preserves every child
request in both directions. The cast also retains the type entry
certificate. Its type and initial unary operand have their own child trees.

All seven exits of `parse_binary` require
[PhraseResult.Infix](specs/PhraseResult.antt). For any proposed final
state and result, equality with the returned pair is equivalent to a
grammar derivation at the requested minimum precedence and depth cap
256. A success or an error other than depth exhaustion persists at
every larger cap. With [Ready](specs/DepthRoom.antt) at phase 5,
exhaustion is impossible. The six error exits cover seven grammar
cases because both stalled extensions use the same progress check.

[InfixProof](specs/InfixProof.antt) compares successes and failures
in the same relation at each precedence level. Both runs must agree
on the longest operator starting with `>`, whether the chain continues,
and whether to read a type after `as` or `satisfies`. A binary operator
determines the exact minimum precedence for its right operand.
Allowing any smaller minimum broke agreement. [LoopProof](specs/LoopProof.antt)
compares the two loops through normal termination, errors, stalled steps
and further iterations.

[UnaryProof](specs/UnaryProof.antt) shows that the operator kind is
fixed by the current token, async and TSX flags and any lookahead
after `await`. It includes the type inside an angle-bracket assertion,
postfix updates on the same line and the diagnostic for a prefix
expression before exponentiation. Weakening the exponent check broke
the exclusion of success at `**`. Prefix `++` and `--` require a
left-hand-side expression. The 44 update cases include parenthesized
postfix operands, chained accesses and unary operands. Switching
the operand to decorator mode broke both success and failure proofs.

An unparenthesized JSX element can be a unary or binary operand.
It cannot start a call or property chain. Grouping it first permits
both. [Roots](specs/Roots.antt) excludes JSX from primary and
left-hand-side results. The 105 JSX cases compare those boundaries,
update and constructor targets, infix expressions and tag openers.
Rejecting a tag that starts with an ordinary identifier failed the
lookahead proof at token kind 80. Excluding JSX from the unary
roots also failed the tree postcondition on the TSX return path.

[DecoratorProof](specs/DecoratorProof.antt) checks the expression
after `@` in decorator mode. For decorated class expressions it
compares the entire modifier result before parsing the class. A
missing class can take priority over a later modifier error. Requiring
the original diagnostic only at `class` when no earlier error applies
broke agreement on the other tokens.

[ModifierLook](specs/ModifierLook.antt) compares the lookahead for
`export default`, `const` and static blocks. [ModifierProof](specs/ModifierProof.antt)
tracks the decorator phase, whether `static` was seen and all four
flags. The shorter modifier result projects just the async flag.
Checking for a duplicate `const` in place of a duplicate `static`
broke the proof that stopping excludes another modifier.

[ParameterProof](specs/ParameterProof.antt) distinguishes a `this`
receiver with or without preceding modifiers from an ordinary
parameter. It follows rest and optional markers, destructuring,
annotations and defaults through both parenthesized and bracketed
lists. Fixing conditional types to enabled for every parameter
broke agreement with the caller’s mode.

[CopyProof](specs/CopyProof.antt) proves that `append_nodes` has a
unique result and output vector for any destination and source.
Success is equivalent to every source node having a subtree start
at or before its own index. If the destination already satisfies
this property, it retains it on both success and failure. Allowing
a copied node to refer one position forward broke the proof of the
first failure. [CopyDriver](specs/CopyDriver.antt) constructs the
full output for any source satisfying this bound. Its `valid` theorem
uses forest growth from an empty vector to establish the bound for
every successful expression constraint value. The proof of the actual
[copy failure branch](proofs/Signatures.antt) uses that theorem to
derive a contradiction. Adding one to the relocation offset broke
the construction.

[CopyView.reindex](specs/CopyView.antt) transports the interpretation of
any interval inside the copied prefix. Both ends of the interval move
by the original destination length. Omitting the interval's lower offset
broke the proof even for an empty child list. The `view` postcondition
of `append_nodes` proves that every complete source forest copies
successfully and that the appended rows have exactly the original view.
An arbitrary destination is allowed.

[ConstraintProof](specs/ConstraintProof.antt) proves agreement for generic constraints and defaults
given agreement for their recursive children. The lookahead distinguishes a type bound from the
expression fallback. The latter saves a separate expression tree, resumes the outer parser for
the default type, then copies the saved nodes. Agreement includes the entire resumed state and
the diagnostic when a child or the copy fails. Weakening state preservation after the copy to
token equality alone prevented AnTT from proving agreement.

[ConstraintGrammar](specs/ConstraintGrammar.antt) defines the expression used when
a type parameter's `extends` clause falls back to a value. A unary operand can stand
alone or begin a power. In the latter case the grammar requires the right operand
at exponentiation precedence, even when it fails. Changing only that failure's
precedence from 11 to 0 broke both directions of
[ConstraintCorrespondence](specs/ConstraintCorrespondence.antt).
[ConstraintValueResult](specs/ConstraintValueResult.antt) proves that a derivation
with recursive grammar trees determines the entire parser state and result.
An ordinary result persists at every larger depth limit. A valid, fresh cursor
with the phase-six depth budget guarantees an ordinary result.

[ParameterTailGrammar](specs/ParameterTailGrammar.antt) separates an optional
type constraint and default from the expression case. Lookahead after `extends`
selects the branch. For an expression the parser restores the outer node list
before reading the default and appends the saved expression last.
[ParameterTailCorrespondence](specs/ParameterTailCorrespondence.antt) preserves
the exact recursive calls for both branches, including failed operands and
defaults. Forcing conditional types on in each type request broke the proofs
in both directions. [ParameterTailResult](specs/ParameterTailResult.antt)
proves uniqueness, stability at larger depth limits and sufficiency of the
phase-six budget for the expression branch and the complete tail.

The `grammar` postconditions of `constraint_value`, `expression_constraint`
and `type_parameter_tail` require these results at the executable depth limit
of 256. [Signatures](proofs/Signatures.antt) covers four returns per function,
including the unreachable copy failure. Passing `false` in place of the caller's
conditional type mode on the expression branch broke the derivation at that return.

[GenericProof](specs/GenericProof.antt) discharges the type-parameter list step for both
conditional type modes. It compares modifier sequences including the repeated static guard,
the contextual name or its diagnostic, the constraint and default, and every separator
through the closing angle or first failure. Changing the item node from TypeParameter (169)
to Parameter (170) broke the proof at the tree action.

[MethodProof](specs/MethodProof.antt) composes type parameters, value parameters and the
return annotation for both arrows and methods. It compares block bodies, semicolon endings,
missing bodies and function names. Parameter and block parsing use the declared async and
generator flags. The return annotation uses the outer generator flag and enables async in
an async context or for an exported declaration. Dropping the export condition failed at
the annotation child. Successful method completion restores the outer flags before closing
the node.

[ArrowLook](specs/ArrowLook.antt) proves that candidate detection, the async prefix, TSX
generic lookahead, typed parameter lookahead and a single unparenthesized parameter agree.
In TS a less-than token starts a speculative signature only before `const` or
a name allowed in the current await and yield context. The `arrow-angle`
cases include empty lists and `<in T>`. Both used to reach a successful
signature and consume the arrow. A declined probe restores the original
state even after an `async` prefix.

In TSX the separator after `const` is read at offset three in the token
sequence. TypeScript 5.9.3 also takes this branch without first requiring
a property name after `const`. The [Lean rule](../../lean/Spec/TypeScript/Full/Rules/ArrowProbe.lean)
requires a name. The diagnostic on malformed input can still differ from
the compiler, for example on `let f = <const {},>(x) => x;`.

[ArrowStart](specs/ArrowStart.antt) states the four decisions in terms of
token kinds at fixed positions. [ArrowStartProof](specs/ArrowStartProof.antt)
proves both directions for each decision. A name followed by `=>` is a
candidate. In `async => x` the async token is the parameter. Otherwise
an async prefix emits the modifier and leaves the line check to its
caller. A parenthesized head can commit on a typed or optional parameter,
a modifier followed by a name other than `as`, an ellipsis, or a closing
parenthesis followed by `=>`, `:` or `{`. Exclusion applies only after the
definite test fails. Moving the TSX separator test from position three
to two after `const` broke the generic case of the proof.

Head selection alone does not determine the compiler's error recovery.
With `let f = <const #k,>(x) => x;` the compiler recovers the private
name, completes the arrow and reports TS18016. Replacing `#k` with
`extends` or omitting it gives TS1359. Rattle rolls back the speculative
signature and reports the fallback error. Both prefixes, with and without
`async`, agree with the compiler when the `=> x` suffix is removed.

[ArrowProbeProof](specs/ArrowProbeProof.antt) combines these results with the signature step.
It compares the restored state on a newline, JSX choice or failed speculation, and the
consumed arrow or first diagnostic on a committed parse. Allowing a tentative signature
to roll back diagnostic 2321 broke agreement between rejection and rollback.

[ArrowProbeGrammar](specs/ArrowProbeGrammar.antt) gives the probe a
separate body in the recursive grammar. A simple parameter emits an
identifier and closes a parameter node. After an async modifier its
arrow must follow on the same line. Compound heads request a signature,
including on a failed tentative parse. A definite head propagates any
signature failure. An ambiguous head propagates exhaustion and can roll
back an ordinary failure.

The final decision can restore the original state, report a missing
arrow, defer the diagnostic at an opening brace or consume the arrow.
The return annotation flag depends on the final row and the number of
rows added. [Correspondence](specs/ArrowProbeCorrespondence.antt)
preserves every requested signature in both directions, including the
state reached before a rollback.

All nine returns of `arrow_start` require
[PhraseResult.ArrowProbe](specs/PhraseResult.antt). A proposed state
and probe result have a derivation at depth cap 256 if and only if
they equal the returned pair. This includes the flags and deferred
byte offset on a successful probe. An ordinary result persists at
larger caps. [Ready](specs/DepthRoom.antt) at phase 1 rules out a
depth error.

[ArrowChoice](specs/ArrowChoice.antt) distinguishes an absent head, a failed
probe and a provisional body. In the middle arm of a conditional, an
ambiguous head with a return annotation needs a colon after the body.
If that colon is absent, `try_arrow` restores the checkpoint unless the
body ran out of depth. [Agreement](specs/ArrowChoiceProof.antt) compares
both the probe and the body even on rollback. [Replay](specs/ArrowChoiceReplay.antt)
lifts both calls to a larger budget. [The evaluator](specs/ArrowChoiceDriver.antt)
constructs the choice used in the expression induction.

[AssignmentProof](specs/AssignmentProof.antt) discharges both arrow bodies and assignment
expressions. It uses the probe outcome to separate a lambda from an infix expression, checks
the contextual yield choice, and compares the assignment target, conditional branches and
recursive right operand. The error state includes the restored `no_in` flag before checking
the colon. Forcing it to false failed on a missing colon.

[IterationProof](specs/IterationProof.antt) compares the optional await keyword, initializer,
three header forms, required statement and closing tree action of a for loop. It handles
both empty slots in a traditional header and preserves the expression context on errors.
Removing the await guard for a missing `of` prevented the proof from ruling out a valid
`in` loop on the same tokens.

[Switch](specs/Switch.antt) and [SwitchProof](specs/SwitchProof.antt) prove agreement for
switch statements. A prefix can end between clauses or inside one. Its contract accepts any
legal continuation in that phase, with the original switch mark, clause mark and node kind.
The proof follows the discriminant, labels and nested statements on both paths, including
the two distinct checks for progress. Allowing equality in the advancing branch made it
overlap the stalled branch and broke agreement.

[FieldProof](specs/FieldProof.antt) handles class field markers, annotations, initializers
and terminators. The proof includes all field diagnostics and the final property declaration
node. Skipping restoration of the async, generator and `no_in` flags after a successful
initializer failed at the field terminator. The same module proves the index signature
sequence of bracketed parameters, annotation and member end for use in classes and types.

[MemberLook](specs/MemberLook.antt) proves agreement for static blocks, accessors, index
signatures and the start of class and type members. The maximal modifier scan tracks the
token, preceding line break and whether it consumed a modifier. Omitting that last flag
from the scan step broke uniqueness of the lookahead state.

[MemberProof](specs/MemberProof.antt) composes those lookaheads with the member parser.
The proof separates empty elements, static blocks, missing members, index signatures,
accessors, constructors and ordinary methods or fields. Disabling the async parsing flag
on the static block path broke the link to the nested block proof.

[PropertyProof](specs/PropertyProof.antt) handles object literal members from spread or
modifier selection through the method, accessor, shorthand or explicit value. It compares
the contextual name test before consuming the key and both optional punctuation marks.
Using the ordinary property assignment node (304) for a shorthand (305) broke agreement.

[TemplateProof](specs/TemplateProof.antt) compares the raw or tagged scan,
the expression with `in` enabled, the rescan at the closing brace and each
middle or final span. It also proves the same loop agrees for template
literal types given agreement of their type substitutions. Changing the
expression's root kind from 229 to 228 failed at the final span.

[NamespaceProof](specs/NamespaceProof.antt) distinguishes dotted names,
external modules and global augmentations. After the name it compares
a recursive declaration, an ambient semicolon or a block of statements.
The block proof takes the closing kind as a parameter. Substituting
an ordinary block (242) for a module block (269) failed at the outer
declaration's tree equality.

[HeritageStart](specs/HeritageStart.antt) gives the predicates used
by the `class_name` and `base_start` postconditions. A class can be
named `implements` unless the next token starts an implements clause.
Inside a clause, `implements` can start a base when the following
tokens cannot start an expression. A leading `{` uses the object
literal test, including the token after an empty object. Other bases
start with a left-hand-side expression. [HeritageDecision](specs/HeritageDecision.antt)
proves both equivalences, including the case of `import` after
`implements`. The token-kind bound excludes impossible scanner results
when reasoning about arbitrary input states.

The `heritage-start` group covers 64 class and 48 interface cases in
TS and TSX. In `class implements #private {}`, Rattle treats the
private identifier as a clause follower and reports TS1109 at byte 17,
as do TypeScript 5.9.3 and 6.0.3. Lean's `Full.classImplements` uses
`NameRole.property.accepts`, which excludes a private identifier.
The two lookahead decisions differ on this input.

[BaseProof](specs/BaseProof.antt) shows that the lookahead for a
class name or a heritage base has one answer, including ambiguous
`implements`, `import` and empty object expressions. Each base starts
with an ordinary expression chain. Agreement on that chain and any
additional type arguments fixes the output, including reuse of an
existing expression with type arguments. Forcing heritage mode on
the chain broke the proof for a rejected base.

[HeritageGrammar](specs/HeritageGrammar.antt) starts each base with
an ordinary expression chain. It reuses an existing
ExpressionWithTypeArguments node. Otherwise it reads a following
type argument list if present and wraps the result. A comma permits
another base. At a bad follower, the grammar selects TS1109 at the
start of the list or after a comma, and TS1005 when a comma was
needed, subject to the current token's diagnostic. A step that fails to advance past
the base or clause start selects TS1128.

[HeritageCorrespondence](specs/HeritageCorrespondence.antt) translates
both ways, preserving the child calls through each comma, clause and
failure. [HeritageExpansion](specs/HeritageExpansion.antt) attaches
a grammar tree to each child and proves that a base or a complete
list of clauses has at most one final state and result at any given
depth limit.

[HeritageResult](specs/HeritageResult.antt) requires the resulting
grammar on all four exits of `parse_heritage` and all five exits of
`heritage`. Ordinary outcomes persist at larger limits. The sufficient
room conditions are `Ready cap 3` for one base and `Ready cap 0` for
a list. Consuming the heritage keyword before attempting the first
base makes room for that call.

[HeritageProof](specs/HeritageProof.antt) follows both loops of
`extends` and `implements`, including comma handling, failed bases,
unexpected followers and stalled steps. Given agreement on each
base's child calls, it determines the whole clause list. Allowing
the cursor to stay put broke the proof that a stalled step excludes
continuation.

[ClassProof](specs/ClassProof.antt) composes the optional class
name, type parameters, heritage clauses, opening brace and member
loop. It checks the async context for exported classes, restoration
on success and the distinction between class expressions and
declarations. Interchanging the two root kinds failed at the closing
brace.

[EntityProof](specs/EntityProof.antt) proves uniqueness for the qualified
names used by import aliases and type references. It covers both
identifier modes, the caller's missing-name code, the stop after a dot
before `<`, errors on the right of a dot and every completed qualification.
Using node kind 166 in place of QualifiedName (167) broke the loop proof.

[SpecifierProof](specs/SpecifierProof.antt) shows that a named import
or export list determines its final state and status. It follows up
to three tokens after `type`, distinguishes `as` as a name from `as`
introducing an alias and checks the local binding in import mode.
Swapping import and export specifier kinds failed the final equality
for a single item.

[AttributeProof](specs/AttributeProof.antt) compares the key, colon,
assignment expression and optional comma of each import attribute.
The loop tests progress even for the final item without a comma.
Given agreement on the value expressions, the first failure or
completed list is unique. Using the list kind for an individual
attribute failed the proof at the delimiter.

[SourceProof](specs/SourceProof.antt) distinguishes string module
names from expression sources and checks whether `with` or `assert`
on the same line starts an attribute list. It also compares the
outer braces, key and optional comma of import-type options. Treating
a string module name as an identifier failed the emission proof.

[AliasProof](specs/AliasProof.antt) uses the token after `require`
to separate a qualified alias from an external module reference.
It compares the source, both parentheses and the final semicolon,
including early errors. Substituting the import-equals wrapper for
the external reference wrapper failed the tree comparison.

[ImportClauseProof](specs/ImportClauseProof.antt) compares the optional
default binding, comma, namespace or named list, and required `from`.
The proof checks the clause wrapper before consuming `from`. Asking
for `as` there instead failed on the final token expectation.

[ImportProof](specs/ImportProof.antt) discharges the import statement
induction step. It fixes the lookahead through `type`, `defer` and
`from`, separates import aliases from ordinary declarations and joins
the clause, module source and terminator proofs. Expression sources
and attribute values use the corresponding child runs. Reversing
the Rattle string test after `defer from` failed the prediction proof.

[ExportBindingProof](specs/ExportBindingProof.antt) compares the optional
`type`, named exports, and star exports with and without a namespace
alias. It accounts for the required `from` and the error after a final
`as`. Moving that error from the end of `as` to the start of the EOF
token in Rattle broke the proof.

[ExportProof](specs/ExportProof.antt) discharges the export statement
induction step for assignments, global names, local lists and
re-exports. It follows expression and source children, distinguishes
the three output kinds and restores the incoming async context only
after the semicolon succeeds. Forcing async mode on return in Rattle
failed the derivation and context checks.

[EnumProof](specs/EnumProof.antt) compares the enum name, member loop,
closing brace and restored context. Each member uses its own property
name and initializer runs. Missing separators, bad starts and stalled
iterations have separate outcomes. Substituting error 1132 for the
missing-comma error 1357 in Rattle failed the member proof.

[ModifierPath](specs/ModifierPath.antt) proves that signature
modifiers stop at a unique cursor and node list in each mode.
It tracks whether `static` has appeared and distinguishes emitting
nodes from lookahead. Testing for `type` instead of a repeated
`static` in Rattle broke the proof.

[TypeSignatureProof](specs/TypeSignatureProof.antt) connects generics,
parameters, return annotations and accessor bodies to their linked
runs. It compares early errors, the member terminator and restored
contexts. Testing for an opening brace in place of the forbidden
arrow in Rattle broke the proof.

[TypeMemberProof](specs/TypeMemberProof.antt) separates call,
construct and index signatures from named members. It checks the
accessor lookahead and optional question mark before comparing the
method or property tail. Returning a call signature for a constructor
in Rattle failed with node kind 180 where the grammar required 181.

[TypeBodyProof](specs/TypeBodyProof.antt) composes those members in
source order, including empty lists, member failures, stalled progress
and the closing brace check at EOF. Requiring an opening brace at the
end of the list in Rattle broke the closing proof.

[TypeDeclarationProof](specs/TypeDeclarationProof.antt) compares
type names, line breaks, type parameters and both declaration tails.
Interfaces use the heritage and body proofs. Aliases distinguish
`intrinsic` from qualified names and follow the linked type run
when needed. Reversing the Rattle dot test changed the generated
goal name and left both alias value branches unproved.

[DeclarationProof](specs/DeclarationProof.antt) discharges declaration
dispatch. The modifier result fixes the cursor and flags. The token
there selects one of nine branches, including the missing declaration
diagnostic. Namespace errors distinguish exported, decorated and
global forms. Swapping the async and default flags passed to the
Rattle function parser broke the child run proof.

[FunctionProbeProof](specs/FunctionProbeProof.antt) compares the
constructor test and function-type lookahead. It handles direct
signatures, names and destructuring after modifiers. A failed
binding gives a negative answer unless the child hit the depth
limit. Replacing 2321 with 1131 in Rattle broke the probe proof.

[CallableProof](specs/CallableProof.antt) follows the type parameters,
parameters, arrow and return type of a callable type. It compares
the optional `abstract`, required `new`, output node and depth change
for constructors. Emitting a function type for a constructor in
Rattle broke the derivation and dispatch checks.

[SeparatedProof](specs/SeparatedProof.antt) proves agreement of a
type list given agreement of its members in both modes. A leading
separator activates the wrapper just as a separator between members
does. The proof covers missing operands and stalled iterations.
Requiring a wrapper even for an unmarked singleton failed on the
last member.

[UnionProof](specs/UnionProof.antt) instantiates the list theorem for
intersections inside unions. Given operand agreement, it proves
agreement including the guarded lookahead and errors 1385 through
1388. Replacing the intersection code 1387 with 1385 in Rattle
failed the constituent proof.

[InferProof](specs/InferProof.antt) compares the name, optional
constraint, rollback and both output wrappers of an `infer` type.
It uses the constraint child even when the parser discards its
result. Testing for a colon instead of a question mark in Rattle
broke both successful constraint branches.

[TypeSuffixProof](specs/TypeSuffixProof.antt) compares the line and
type-start lookahead for a single postfix step, then the non-nullable,
nullable, array and indexed-access outcomes. It requires the linked
index type run when the bracket contains a type. Emitting an array
for indexed access in Rattle broke the node comparison.

[TypeOperandProof](specs/TypeOperandProof.antt) reduces operand
agreement to agreement on atomic types. It follows recursive
operators through depth exhaustion and child errors, separates
`infer` and compares the entire suffix loop. Emitting an infer
node for an operator in Rattle broke the derivation and root checks.

[ConditionalAgreement](specs/ConditionalAgreement.antt) relates each
`parse_type` run to a production in both directions. The
[compiler extractor](compiler.mjs) checks the conditional guard and
context helpers in TypeScript 5.9.3. It reads the operand modes and
punctuation into [CompilerLookahead](specs/CompilerLookahead.antt).
After the union, the parser takes `extends` only in an enabled context
without a preceding line break. The bound disables conditionals and
both arms enable them. The proof covers missing punctuation and errors
from each operand. Ignoring the line break or enabling conditionals in
the bound failed the proof in both directions.

[CompilerTypeSeries](specs/CompilerTypeSeries.antt) generates the two
precedence levels from the checked loop, callbacks and factory node kinds.
[SeparatedProof](specs/SeparatedProof.antt) converts between a prefix
accumulated by a loop and a grammar that reads the leading separator,
first operand and remaining operands in order. A leading separator
requires a wrapper even for one operand. [SeriesAgreement](specs/SeriesAgreement.antt)
applies this conversion in both directions at both levels, retaining
the child runs. All six exits of the two loops carry the resulting
postconditions. Substituting a bar for the ampersand, changing the union
node kind to 194 or wrapping a lone unmarked type broke verification.

[ConstituentAgreement](specs/ConstituentAgreement.antt) connects the
compiler's callable guard and diagnostic table to every constituent
of both series. A leading separator or a separator before the next
operand triggers the test. An inner `&` chooses the intersection diagnostic
even after a union separator. The compiler tests cover function and
constructor signatures, leading trivia and missing return types.
All four exits of `parse_constituent` carry the rule, including failure
during a speculative binding. Swapping the two constructor codes broke
both directions of agreement. Using the first token start in place of
the full start broke both diagnostic proofs. The parenthesized probe
still uses the local parameter and binding rules. Rattle returns a first
diagnostic where the compiler also constructs a recovered signature.

[SeriesResult](specs/SeriesResult.antt) proves uniqueness and stability for
the union, intersection and constituent productions. The actual functions
carry the theorem on all ten returns. Each has a non-exhausted answer
from `Ready cap 2 a`. Swapping the outer and inner flags broke verification.

[SeriesGrammar](specs/SeriesGrammar.antt) uses the recursive operand
grammar at the leaves. When either separator is active, it tests for a
function before looking for a constructor. A failed binding probe that
exhausts the depth budget keeps the binding request and returns TS2321.
[ConstituentCorrespondence](specs/ConstituentCorrespondence.antt) also
keeps the requests from an ordinary negative probe before the operand.

[SeparatedTransfer](specs/SeparatedTransfer.antt) proves that translating
each item preserves the requests of the whole list, including a rejected
last item or a stalled separator. [SeriesCorrespondence](specs/SeriesCorrespondence.antt)
applies this proof first to intersections and then to unions. Every one
of the ten returns above requires [SeriesGrammarResult](specs/SeriesGrammarResult.antt).
At limit 256 a proposed state and result have a recursive derivation
exactly when the parser returns them. The same stability and sufficient
depth conditions apply. Dropping the outer guard in the parser or using
the constructor diagnostic for a function in the grammar broke the proof.

[ConditionalGrammar](specs/ConditionalGrammar.antt) selects a scoped
entry for `typed` and a body with conditionals disabled for `constraint-body`.
A same-line `extends` after a union starts a conditional when the mode
permits it. The bound runs in the current scope with conditionals disabled.
Both branches start a fresh type scope and allow conditionals. An entry
restores the outer async, generator and decorator flags even on failure.

[ConditionalCorrespondence](specs/ConditionalCorrespondence.antt)
translates all twelve outcomes in both directions. The first failure
determines which requests survive. A missing colon retains the head,
bound and true branch but makes no request for the false branch.
Disabling conditionals in the false branch or requiring a second `?`
in place of `:` broke both directions. Allowing a line break before
`extends` in the parser broke the prefix proof. Forcing the conditional
mode to true in [the return contract](src/parser/types.rt) failed at
all sixteen returns.

[PhraseResult.TypeEntry](specs/PhraseResult.antt) is required on the
return from [`parse_type`](src/parser/types.rt). All sixteen returns from
`type_expression` require [ConditionalResult.Result](specs/ConditionalResult.antt)
in either mode. A proposed state and result have a recursive grammar tree
at limit 256 exactly when the function returns them. This covers failure
of the speculative function test as well as errors in the bound and arms.
For a constraint, the body uses the same mode as `PhraseResult.Constraint`.

[TypeProduction](specs/TypeProduction.antt) also gives the actual `parse_type`
return at budget 256 a unique final state and result for the local grammar.
A result other than depth exhaustion agrees with every larger budget and
with every other budget that avoids exhaustion. The entry condition
`Ready cap 3 a` suffices to rule out exhaustion. For any valid, fresh
cursor state the theorem constructs a stable result at the starting depth
plus seven plus eight times the byte length. Successful tree interpretation
requires a well-formed incoming node prefix. The general theorem still
uses local rules for recursive calls.

[CallableResult](specs/CallableResult.antt) also characterizes the callable
branch of `parse_type`. At any depth limit, a proposed state and result
have a [callable derivation](specs/CallableGrammar.antt) exactly when
entry has room for one more level, the head selects a callable, and
the pair equals the result of the type run. The parser contract applies
this theorem at 256. Ordinary answers persist at larger limits. The
grammar restores the caller's async, generator and decorator flags on
errors as well as successes. The callable node closes only on success.

A constructor begins with `new` or `abstract new`. The proof that the
lookahead agrees with consuming `abstract` rules out a missing `new`.
For a function the [lookahead](specs/FunctionLookahead.antt) keeps the
speculative binding request, including a rejected binding. A failed
binding gives a negative answer unless it reports depth exhaustion.
[FunctionLookaheadResult](specs/FunctionLookaheadResult.antt) proves that
all four exits restore the entire parser. The [modifier rule](specs/SignatureModifierGrammar.antt)
stops before a second `static`. Its speculative mode preserves the node list.

[CallableCorrespondence](specs/CallableCorrespondence.antt) translates both
ways and preserves the exact child requests. Generic and parameter lists
inherit the conditional-type flag. The type after `=>` enables conditionals.
Requiring square brackets for parameters, reading `static` in place of
`abstract`, or fixing the inherited mode to true each broke the proof.
Compiler error recovery remains a separate comparison.

[TypeStepProof](specs/TypeStepProof.antt) compares one level of
type parsing given atomic and recursive child agreement. It separates
depth exhaustion, failed lookahead, callable types and ordinary types
with an optional conditional tail. It checks both punctuation tokens
and the restored outer context. Allowing both entry and exhaustion
at depth 256 failed the disjointness proof.

[TypeRecursionProof](specs/TypeRecursionProof.antt) performs structural
induction over the scoped entry, constraint and conditional branches
of the linked type grammar. It takes atomic type agreement as a
premise. Allowing a conditional type at the top of the constraint
broke the first recursive branch.

[MappedProof](specs/MappedProof.antt) connects the mapped parameter,
optional key remapping, modifiers, value annotation and remaining
members to the child runs. Asking for `readonly` in place of `?`
after the bracket in Rattle broke the successful transition and
the modifier error proof.

[ObjectTypeProof](specs/ObjectTypeProof.antt) distinguishes mapped
types from ordinary type literals by comparing the signed modifier
and bracket lookahead, including the contextual name and `in`.
It then compares the selected body and wrapper. Searching for
`as` in place of `in` in Rattle broke the prediction proof.

[TupleProof](specs/TupleProof.antt) compares the tuple label and
rest lookahead, names, colons, element types and separators. It
checks when a postfix nullable node becomes an optional element.
Rewriting that node to a rest element in Rattle broke the proof.

[TupleProduction](specs/TupleProduction.antt) relates a tuple run in both
directions to the opening bracket, members separated by advancing commas
and the closing bracket. [TupleMember](specs/TupleMember.antt) and
[TupleElement](specs/TupleElement.antt) give the members and their types.
[TupleResult](specs/TupleResult.antt), [TupleMemberResult](specs/TupleMemberResult.antt)
and [TupleElementResult](specs/TupleElementResult.antt) attach uniqueness
and the depth guarantees to all four returns of `parse_tuple`, all six of
`parse_tuple_member` and all four of `parse_tuple_type`. The member clause
assumes a valid cursor or one just after a consumed token. The list
proof supplies that fact for each member after the bracket or a comma.
Closing with node 203, reporting 1005 for a stalled list in the
specification or finishing node 203 in Rattle each failed the trial.

The recursive tuple grammar uses [TupleValueGrammar](specs/TupleValueGrammar.antt)
for the type request and [TupleMemberGrammar](specs/TupleMemberGrammar.antt)
for the label. A rest element starts its child after the ellipsis. An
ordinary element can convert a nullable root to an optional one only
when the root and its child start together. A positive label test at a
valid member site guarantees both the label and its colon.
[TupleCorrespondence](specs/TupleCorrespondence.antt) preserves every
child request in both directions, including the last request when
a member fails or a comma step stalls.

[TupleGrammarResult](specs/TupleGrammarResult.antt) gives an exact
grammar result on all four exits of `parse_tuple`. The two inner
contracts apply at the member sites described above and at every
element entry. The sufficient conditions are `Ready cap 0 a` for the
list and `Ready cap 3 a` for members and elements. For any supplied
mark, [tuple-selection](proofs/Arguments.antt) proves that a proposed
state and result have a tuple derivation exactly when `parse_base`
starts at `[` and returns that pair. Removing the request for a
rejected member or starting a rest type before the dots broke the proof.

[AtomicProduction](specs/AtomicProduction.antt) carries both the tuple and
template results through non-array type dispatch. A template with no
substitution takes the literal branch. For a template head,
[TypeTemplateSpan](specs/TypeTemplateSpan.antt) uses the cursor after the
head or preceding middle to justify rescanning the closing brace. It
derives the exact untagged leaf and span row. The scanner can return only
a middle or a tail here, so continuing on a middle agrees with stopping on
a tail. [TypeTemplateProduction](specs/TypeTemplateProduction.antt) relates
the loop in both directions to a nonempty sequence of substitutions. It
includes child failure, missing-brace diagnostic priority, stalled progress
and success. Each child has the conditional type production in enabled mode.

[TypeTemplateResult](specs/TypeTemplateResult.antt) gives all four exits of
`parse_template_type` a unique final state and result at depth limit 256.
Ordinary outcomes persist at larger limits. For a valid entry state with a
template head, `total` constructs an ordinary answer at the sufficient bound.
Success with the original mark gives the ordered tree layout. In isolated
trials AnTT rejected repeating on a tail, closing a span as node 204,
stopping Rattle on a middle and substituting the initial state for the
returned state. The last mutation failed at all four exits.

The compiler inventory counts one entry for `parseTemplateType`. The two
span helpers are inlined in this loop. The generator checks the compiler's
invalid-head retry and untagged rescan calls. Scanner flags, cooked strings
and recovered compiler trees remain outside the equivalence. With the
optimized binaries of `fabe9cdb9`, the `template-types` group matched all
36 standard scans, 18 accepted trees and 18 first syntactic errors across
TS and TSX. Run `node oracle.mjs tree template-types ../bazel-bin/typescript/tree`
from this directory after `make check`.

[DocFunctionProof](specs/DocFunctionProof.antt) proves agreement for JSDoc function types given the parameter and annotation calls. It includes the opening and closing parentheses, stalled lists, failed parameters and the final function type span. Changing the required closing parenthesis to a bracket failed the implementation proof.

[ReferenceProof](specs/ReferenceProof.antt) proves agreement for type references, queries and import types. It compares both optional keywords, the import argument and options, qualified names, line-sensitive type arguments, spans and diagnostics given agreement of recursive calls. Substituting a type reference node for an import type failed the derivation and tree checks.

[PredicateProof](specs/PredicateProof.antt) proves agreement for assertion subjects, optional `is` types, line-sensitive `this` predicates and parenthesized types using agreement for the enclosed type. Changing the private identifier diagnostic from 18016 to 1003 failed the subject proof.

[NamedProof](specs/NamedProof.antt) resolves the named type alternatives using lookahead and the same-line test for `asserts`. Its cases include `void`, qualified primitive names, the two meanings of `function` and ordinary references. Replacing the dot test with a colon broke both primitive and reference returns in `parse_base`.

[LiteralTypeProof](specs/LiteralTypeProof.antt) proves agreement for negative numeric types, wildcard types and nullable or unknown types. It uses the one-byte boundary for splitting `*=` and `??` and assumes agreement for the recursive nullable operand. Resuming at the end of the question token instead failed three implementation obligations.

[AtomicProof](specs/AtomicProof.antt) combines the alternatives for every starting token except `!`. It separates end of file from invalid starts and includes the ordinary, rescanned, object, tuple, template and named type branches. Moving the end-of-file diagnostic from the preceding token end to the end-of-file token start failed the implementation proof.

[TypeEntry.missing-type](specs/TypeEntry.antt) reports TS1110 at the
preceding token end for EOF and for an unterminated block comment.
[AtomicProduction.Invalid](specs/AtomicProduction.antt) requires this
position on the invalid comment branch and the ordinary scanner
diagnostic on other invalid tokens. The scanner still reports TS1010
when called directly. The `missing-type-eof` group covers 360 TS and
TSX cases including annotations, type aliases, constraints and the
different priorities after `as` and `satisfies` in control statements.
The separate `condition-recovery` probe crosses all five control heads,
23 incomplete conditions and five trivia endings in TS and TSX. Run
`node oracle.mjs tree condition-recovery ../bazel-bin/typescript/tree`
from this directory after building to compare all 1,150 cases.

[TypeProof](specs/TypeProof.antt) discharges atomic type agreement by
induction over `!` prefixes. It tracks the mark of each nested type,
the 256-level limit, restoration on success and the full state on error.
It supplies the induction steps for both `typed` and `constraint-body`.
Their recursive children can still reach JSX elements or expression
chains. Emitting a nullable node for `!` failed the implementation proof.

[SuffixProof](specs/SuffixProof.antt) fixes the endpoint of a run of
identifier continuations, including hyphens only in JSX mode.
[RegexProof](specs/RegexProof.antt) uses that result for the flags
following an unescaped slash outside a character class. The proof
compares lexer state and the whole result, including reset on a line
break or at end of input. Enabling JSX mode for flags in Rattle broke
the closing slash derivation. This proves scanning boundaries, leaving
regular expression validation outside the grammar.

[JsxNameProof](specs/JsxNameProof.antt) proves that a JSX identifier
has a unique end, spelling diagnostic and result, including the
`this` lookahead. [JsxTagProof](specs/JsxTagProof.antt) extends
this to tag and attribute names with namespaces, dotted properties,
escape errors and stalled lookups. Returning a property access for a
namespaced name failed the Rattle proof.

[JsxExpressionProof](specs/JsxExpressionProof.antt) compares the
three uses of a braced JSX expression. It handles an empty pair,
optional or required spread, the choice of error location, and the
closing brace given recursive sequence agreement. Swapping the
spread attribute and ordinary expression node kinds in Rattle broke
the closing proof.

[JsxAttributeProof](specs/JsxAttributeProof.antt) compares the
entire attribute list, including quoted values, empty lists, spread
attributes, nested elements, expression values and failure to advance.
It uses agreement of recursive sequence and JSX calls. Starting an
empty list at the following token instead of the previous token end
failed the Rattle proof.

[JsxTextProof](specs/JsxTextProof.antt) proves agreement for
whitespace trimming by decoded character, the byte at which JSX text
ends, its first diagnostic and the text node or error. This includes
merge markers and precedence of an unclosed tag at end of input.
Swapping diagnostics 1381 and 1382 failed the scanner proof.

[JsxChildProof](specs/JsxChildProof.antt) compares the full run of
children up to the closing slash, an error or exhaustion of input.
The loop measures the end of consumed text. It uses the recursive
element and expression results and preserves a depth-limit error when
a missing tag could otherwise take priority. Changing the exempt code
from 2321 to 2322 failed both branches of the diagnostic proof.

[JsxEndProof](specs/JsxEndProof.antt) proves agreement for
closing tags and fragments, including the comparison of node
kinds and identifier spellings. It covers the end of a paired
element and the lookahead used for errors in generic arguments.
Changing the mismatched tag code from 17002 to 17015 in Rattle
failed two implementation obligations.

[JsxElementProof](specs/JsxElementProof.antt) supplies the
`jsx-element` induction step. It joins the depth check, tags,
optional type arguments, attributes, children and closing syntax
for fragments, self-closing and paired elements. It compares
the entire state and result, with recursive calls supplied by the
induction. Swapping the offsets for missing fragment and element
closers in the parser broke four implementation obligations.

[JsxElementGrammar](specs/JsxElementGrammar.antt) specifies the opening
angle, tag and optional type arguments, [attributes](specs/JsxAttributeGrammar.antt),
[children](specs/JsxChildrenGrammar.antt) and closing tag. A braced expression
requests a sequence. A nested element requests its own JSX derivation. Text
uses the byte after the previous child, and a successful child must advance
that byte to continue. The error for a failed child or type argument list
can differ from the diagnostic reported by the parent.
[JsxElementCorrespondence](specs/JsxElementCorrespondence.antt) proves that
these requests agree in both directions. Dropping a failed child or using the
parent diagnostic in the type argument request broke both translations.

All 12 returns of [`parse_jsx`](src/parser/context.rt) require
[PhraseResult.JsxElement](specs/PhraseResult.antt). The grammar at depth
limit 256 derives a proposed parser state and result if and only if the
implementation returns that pair. An ordinary result persists at larger
limits. On a valid, fresh entry, `Ready 256 2` rules out exhaustion. This
bound depends on the current depth and the number of source bytes left.

[ItemsProof](specs/ItemsProof.antt) compares argument lists,
array elements and object members. It covers the lookahead for
`import`, elisions, spreads, separator progress, restoration of the
outer `in` mode and errors. It takes agreement of property and
operand calls. Moving an omitted expression to the next comma's
start failed the node proof.

[PrimaryChoice](specs/PrimaryChoice.antt) proves that two primary
expression derivations choose the same alternative. This includes
`import` and `new` lookahead, constructor restrictions, depth,
`async function` on one line and reserved words. Changing the
lookahead after `async` to `class` failed the derivation check.

[PrimaryProof](specs/PrimaryProof.antt) proves that each selected primary expression has a
unique result and outgoing parser, including the node sequence and errors. The proof uses
child agreements for recursive constructors, groups, collections, functions, classes and
templates. Changing the implementation to close a meta-property as a parenthesized
expression failed the derivation and tree proofs.

A missing primary expression at EOF uses the beginning of trailing
trivia for TS1109. The compiler's `createIdentifier` calls
`createMissingNode` with `reportAtCurrentPosition` at EOF. Rattle
represents an unterminated block comment as a scanner error token, so
[AtomStart.missing-expression](specs/AtomStart.antt) also takes the
preceding end for that token. On all other tokens `missing-at-end`
proves the ordinary diagnostic, including scanner error precedence.
This covers an absent operand in `switch (a + /*open` as well as a
standalone initializer like `const π = //comment`. The `primary-eof`
group compares 564 TS and TSX cases including valid continuations.

[TypeListProof](specs/TypeListProof.antt) distinguishes heritage type arguments from a
speculative list, and proves agreement of the instantiation member test, including lookahead
after `?.`. [InvocationProof](specs/InvocationProof.antt) handles the three invocation forms.
A tagged template and a call close different nodes and allow another suffix. A constructor
may omit arguments and stops the chain. Closing the tagged template as a call failed AnTT.

[TailProof](specs/TailProof.antt) composes type argument selection with each possible
continuation. It proves agreement on where the chain stops, whether to parse another
suffix, and which errors take precedence. Swapping the two diagnostic codes for
a missing optional call after type argument selection failed verification.

[AccessProof](specs/AccessProof.antt) and [SuffixAgreement](specs/SuffixAgreement.antt)
prove agreement on a whole chain iteration. This includes the optional access token,
private names, the decorator restriction on indexing, line breaks before non-null
assertions, and the final wrapper for a heritage clause. Reporting 1209 in place of
18030 on optional access to a private name failed the chain proof.

[ChainProof](specs/ChainProof.antt) composes the primary with a loop over suffixes.
The proof reads a chain prefix backwards to supply the continuation. This handles
rejected and stalled steps as well as a normal stop. It supplies the last of the
54 recursive agreement steps, including the constructor, heritage and decorator modes.
The inventory counts constructors of the linked grammar. It does not measure how
much of Microsoft's TypeScript language the grammar covers. Removing the chain step
and reusing the premise failed AnTT.

[FileAgreement](specs/FileAgreement.antt) proves that at any one depth limit, two file
derivations agree on the output. This holds for raw and checked parsing, including at zero
where a statement can fail before dispatch. Forcing the induction to use 256 broke both
the comparison of failed statements and the proof for successful prefixes.

[FileProof.Exact](specs/FileProof.antt) is the `exact` postcondition of
[parse](src/parser.rt) with `File.Parse` and [parse_checked](src/check.rt)
with `File.Checked`. Both directions hold without assumptions on the source
or a competing derivation. Each exit supplies a run for the actual result.
Transport along equality gives the forward direction. In reverse, the proof
walks the actual file prefix, supplying agreement for every statement run
and for a final failed or stalled statement. It compares with any other
derivation, accounting for EOF emission, diagnostic priority and the check.
The output equality includes all kinds, byte spans and subtree indices on
success, and the diagnostic code and byte offset on failure.

[FileProof.Agreement](specs/FileProof.antt) compares the actual result
of each public parser with any other derivation of its file contract
on the same bytes and in the same dialect. Either the results agree
or the proof exhibits a reachable non-EOF state with two statement
runs that disagree on the resulting parser state or status. The
comparison establishes identical initial states from the significant
scan and walks the matching prefix in order. It covers scanner error
priority, failed and stalled statements, EOF emission and the structural
check. Requiring different statuses alone broke the proof. Two
successful steps can still disagree on advancement or on nodes.
The conflicting statement must start at depth zero. Allowing a
successful statement to leave one extra level of depth broke this
proof. Both statements must select the same recursive child and
disagree on its result. If that child is a jump, it must have an
expression operand, with two conflicting sequence runs immediately
after the keyword. This excludes even labelled jumps. The stronger `exact`
postconditions above rule out different outputs directly.

[DispatchAt.step](specs/DispatchAt.antt) reduces agreement of
statement runs to agreement of the child actually selected. It works
inside blocks and at file level. Depth exhaustion, misplaced tokens
and empty statements fix the result directly. Otherwise two runs
select the same one of the ten child rules in the same state. The
proof uses declaration and variable prediction, distinguishing
`const enum` from variable statements and static imports from
expressions. Allowing an expression as well as a static import when
a string follows `import` broke this last comparison. The proof
requires agreement for the selected child on errors too.

[InvalidFile.Exact](specs/InvalidFile.antt) specifies another forced
rejection for both public parsers. After any complete sequence in
[StatementGrammar](specs/StatementGrammar.antt) at a budget of at most
256, the next significant token may be any of the 31
[invalid statement starts](specs/Statements.antt). Trivia can occur
before and between tokens. The suffix is unrestricted once the scanner
has identified that token. An existing scanner diagnostic on the token
takes priority. Otherwise `catch`, `default` and `finally` require 1005
and the other 28 require 1128, all at the token start. The proof shows
that each preceding statement advances and restores the depth budget.
The invalid start forces failure and the diagnostic is unique even
across different budgets. Extending the prefix derivation to a budget
of 255 instead of 256 broke the proof. A separate lemma embeds any
number of clean empty statements at budget one. When the
first visible token is invalid, an alternative premise selects it
from the raw token vector. Changing the expected code for `finally`
to 1128 broke the proof.

[BlockGrammar](specs/BlockGrammar.antt) specifies files consisting of
balanced statement blocks and empty statements, without trivia. Its
constructors use only bytes, offsets, a depth budget and node lists.
A statement needs one unit of budget. Its siblings reuse the same
budget. A block body gets one unit less. The block node follows its
children but points back to the index before the first child.
`extend` preserves the same derivation result with any additional
budget. `unique` compares two derivations starting at the same byte with
the same preceding nodes. If each ends at a closing brace or EOF, both
must end at the same byte with identical nodes, even at different
budgets. The public parser contracts include these stability guarantees
for whole files. Requiring the same tree at every budget down to zero
broke the proof.
`valid` proves that appending EOF and the file root gives
a tree satisfying the full structural check. Changing the block’s
first index to the end of its children broke the `;{;{}}` example.

[BlockProof.exact-block](specs/BlockProof.antt) connects this grammar
to the block rule at any source offset and with any preceding nodes.
Each step of the parser’s block loop leaves a suffix of the specified
statements to parse. At the closing brace that suffix must be empty.
Each successful iteration consumes a statement and advances the next
token. The proof establishes the exact node list, including all spans
and subtree indices, with no pending diagnostic. Increasing the assumed
budget by one beyond the implementation’s cap broke the proofs for
both statement forms.

[BlockProof.Agrees](specs/BlockProof.antt) is an explicit postcondition
of `parse` and `parse_checked`. Given a complete derivation of the
source bytes in the independent block grammar at any budget up to 256,
each parser must return the specified nodes followed by EOF and the
source-file node. Neither success nor a successful structural check is
a premise. The proof covers both TS and TSX, the empty file and arbitrary
numbers of siblings. It excludes both a failed statement and a stalled
iteration of the file loop. Moving the file root start to byte one broke
the proof at EOF. The result is limited to this grammar fragment.

[StatementGrammar](specs/StatementGrammar.antt) extends the independent
grammar to significant tokens. It allows trivia, empty statements,
nested blocks and bare `break`, `continue`, `debugger` and `return`.
An explicit semicolon belongs to the preceding jump even after a
line break. Otherwise a line break, closing brace or EOF permits
insertion and the node ends at the keyword. Allowing insertion before
a semicolon by excluding commas instead broke `terminator-unique`.
The file root starts at the first significant token and ends at the
source length. `stable` proves that every larger budget preserves the
derivation and any successful budget gives the same tree. `valid`
proves the structural check for the resulting file. These are properties
of the grammar alone.

[JumpProof.verify](specs/JumpProof.antt) connects each leaf of this
grammar to statement dispatch both at file level and in a block.
It rules out an operand or label when the terminator is present,
determines how far the semicolon rule advances and proves the exact
new node and the cursor for the next statement. Changing the grammar
to assign the return node kind to `debugger` broke this proof.

[Functional.JumpAgreement](specs/Functional.antt) is a separate
postcondition of `parse_jump`. It covers labels and errors as well as
bare jumps. Every linked run starting at the same state and mark
must agree with the actual final state and status when the rule
calls no expression. This includes a line break after `throw`, where
the rule creates an empty identifier. Requiring only that this step
keep the current depth broke the proof. A jump with an expression
retains its exact sequence run. Agreement for that child implies
agreement for the entire jump. The [recursive agreement proof](specs/Induction.antt) discharges
that sequence premise at every depth budget.

[SequenceProof.Agreement](specs/SequenceProof.antt) turns the actual
comma-expression run into a sequence of assignment runs in source
order. It retains the failing assignment or stalled step when present.
An intermediate prefix can end at a comma. A complete success cannot.
If each assignment on this path is determined, the full sequence is
determined as well. This follows by comparing the first assignment,
the emitted commas, the right operands, the binary nodes built after
each operand and the positions used by the progress check. Reversing
the stalled-step inequality broke both the conversion and the proof
that a stalled step cannot also advance.

[BlockSeries](specs/BlockSeries.antt) describes the opening brace and
zero or more statements in source order using [BlocksAt.Plan](specs/BlocksAt.antt).
The public [Block](specs/PhraseGrammar.antt) contract places each
statement's child tree directly in this series. The `attach` and
`detach` proofs relate those positions to the calls required by the
recursive grammar tree.
A failed statement carries its own error. A stalled statement carries
a successful call and a separate progress error. Reaching EOF before
the closing brace requires the failed delimiter check.

[PhraseGrammar](specs/PhraseGrammar.antt) converts a prefix tree into
the start of that series, then proves the converse by rebuilding the
loop prefix after each statement. A prefix can have several stopping
points. The [parse_block contract](src/parser/statement.rt) proves the
equivalence for every proposed final state and result of the complete
block on all five return paths.

[BlockAgreement.Agreement](specs/BlockAgreement.antt) applies to
`parse_block` with arbitrary contents. It turns the actual run into
an ordered list of statement calls, including a final failure or
stalled call. Agreement for just those calls determines the full
parser state and status. Missing braces, an empty body and a missing
closer at EOF are covered. Changing strict progress to allow an
unchanged offset broke the comparison of a stalled and a continuing
parse. [Induction.agreement](specs/Induction.antt) supplies the nested
statement agreements, including failures.

[StatementProof.Agrees](specs/StatementProof.antt) requires both public
entry points to return the unique tree for any file in this grammar
with a derivation at depth budget 256 or less. The induction compiles
the grammar derivation to the same loop proof used for byte-level
blocks. The opening and closing brace spans and the EOF position now
allow intervening trivia. Forcing the file root to start at byte zero
broke the public result proof. This theorem leaves out labels, jump
operands and other statement forms.

Repetitions require forward movement of the token offset or JSX text cursor.
Their measures subtract the cursor from 2^64. Bounded scans instead count
the bytes remaining. When predicting a type argument, each opening
parenthesis advances the token end or leads to a token other than an opening
parenthesis, which has measure zero. The signature and declaration modifier scans
use the token end with measure zero at EOF. A guard failure returns an error. Termination
alone gives no guarantee that a valid file avoids those errors.

Every recursive production satisfies `Grammar.Frame` on both success and
failure. The final depth is at least the initial depth. When the initial
depth is at most 256, the final depth is at most 256. A statement that
starts below the cap and fails ends strictly deeper because only success
reaches `leave`. The `leave` helper has its own exact transition that
decrements depth and preserves every other field. For both public entry
points a complete file ends at depth zero. A refused parse witnesses a
final state at depth at most 256. Tightening that limit to 255 broke the
verdict proofs for both a pending diagnostic and a parser failure.
The source and TSX mode are unchanged. If a lexical diagnostic
is pending at entry, its exact code and offset survive the call. A failed
probe still restores the original error slot, including an empty one.
The frame alone does not determine when a new diagnostic appears.
[FileFailure](specs/FileFailure.antt) distinguishes grammar refusal,
checker failure and depth exhaustion in the public result.
The arena cannot shrink and
all nodes that existed at entry retain their values. A successful statement
strictly grows the arena. Speculative paths may truncate back to a checkpoint
inside the call. The tuple-type correction may replace the kind of a node
allocated during that call. Both paths preserve the original prefix.

For a recognized merge marker, `ConflictPrefix` excludes every
earlier stopping position. Opening and closing angle markers stop at
the first line terminator. A base or separator section stops at the
next distinct separator or closing marker. Either may run to EOF.
The [uniqueness proof](specs/Comments.antt) shows that any two raw
derivations at a marker give identical tokens. Removing the requirement
to stop at a valid boundary before EOF broke the proof.

[RawProof](specs/RawProof.antt) combines the token-specific proofs at
every byte, including positions at or beyond EOF. The scanner returns a
derivation and agrees with every derivation on kind, start, end, diagnostic
and offset. For a non-ASCII byte that begins no line break, the length of
the maximal whitespace run decides whether to scan a name. If two raw
tokens differed, neither a marker nor any other special case could apply.
The punctuation table would then force equality. Removing the EOF offset
requirement broke the proof. Contextual rescans have separate rules.

[TokenProof](specs/TokenProof.antt) converts each tokenizer loop trace
to a forward walk over the source. Two traces from byte zero agree
through the shorter one’s end byte. At equal end bytes their token lists
are equal. The public tokenizer requires the unique full trace followed by
one EOF token. Letting the loop take a step at EOF broke the conversion.

The `kinds` postcondition of `tokenize` uses [TokenDomain](specs/TokenDomain.antt).
Every token, including trivia and EOF, has kind at most 166 and cannot
be TypeScript's `JSDocCommentTextToken` (82). The proof covers malformed
names, escaped keywords and private identifiers. It also applies to the
significant token after a step and to every valid parser cursor, including
split operators. This matters when comparing property names with the
compiler's `tokenIsIdentifierOrKeyword` test, which accepts every kind
from 80 up. Trying to exclude private identifiers (81) instead broke the
name proof.

[LookProof](specs/LookProof.antt) shows that the parser’s significant
token and newline flag are unique from any starting byte. Only clean
trivia may be skipped. An erroneous comment or conflict marker stays
visible. Inverting the line test for block comments broke the loop proof.

At a raw-token boundary, the same contract proves agreement with a
selection from the complete token vector. `Select` walks the vector and
uses the source only to check line breaks in block comments. Its result
is unique. Starting it with the line flag set broke the agreement proof.
The boundary premise matters because a regex, template or JSX rescan
can leave the parser inside a token of the ordinary scan.

[Restart](specs/LookProof.antt) covers arbitrary starting offsets. The actual
`significant` and `reset` calls supply a sequence of raw trivia leading to
the selected token, including the line flag, and a raw derivation of the token
at its own start. Any complete scan from that offset through EOF selects
the same token and line flag. This allows starts inside an earlier raw token
without requiring a corresponding boundary in the original vector. The
`bump` postcondition applies the result at the previous token's end, followed
by the minus adjustment below. Using its start instead broke the proof.

The converse holds both for an inspected prefix and for any complete scan from
the restart offset. [LookProof.read-back](specs/LookProof.antt) follows the raw
walk and selection together, then `resume` rebuilds the leading trivia, line flag
and span bounds. Allowing the last token to start anywhere broke the reverse
direction. Replacing the complete walk with one ending at its starting offset
broke the forward direction. The `significant` postcondition characterizes the
returned pair by equivalence with `Inspected` for every proposed token and flag.

[DocScan](specs/DocScan.antt) proves the `significant_in` contract for
either scanner mode. In JSDoc mode a line break and a standalone star
select the second significant token. The result retains the first
token's displayed start and the second token's physical span. It
preserves the line break across the skip. The `Select` relation reads a
single raw token list. `Suffix` locates the remainder after the star
and `following` proves that this remainder is a complete scan from
the star's end. For any complete scan from the requested offset, the
returned triple agrees with a proposed triple if and only if `Select`
derives it. Using the second token's start for display broke both
directions. The inspected prefixes also characterize the returned
token and line flag at offsets where no complete scan is available.

[Cursor](specs/Cursor.antt) distinguishes the active mode from the mode
that produced the current token. At the same byte offset a rescan uses
the observed mode. A fresh scan uses the active mode. The progress proof
requires that equal offsets preserve the observed mode, including across
a sequence of parser steps. Reversing the equality test broke the
`reset` transition proof. [AnnotationRules.unchanged](specs/AnnotationRules.antt)
proves that same-line lookahead gives the same answer in either mode.

[DocRules](specs/DocRules.antt) starts the scope after the first token
of the parameter type is already available. Namepaths scan the token
after `module` in that mode. Disabling it broke all three path exits.
Other types parse an optional spread and the type or predicate with the
mode enabled. The enclosing mode is restored before consuming an optional
equals and on type failure. Restoring a constant false broke both exits.
[ReturnProof](specs/ReturnProof.antt) proves uniqueness through restoration,
[DocReplay](specs/DocReplay.antt) retains the child derivation at larger
budgets and [DocValueAgreement](specs/DocValueAgreement.antt) proves
the variadic and optional wrapper layouts.

[Movement](specs/Movement.antt) proves uniqueness of the parser state
after resetting the cursor, advancing or emitting a token. A minus before
a token carrying 1121 changes the diagnostic offset to the start of the
preceding character. Walking back over continuation bytes gives a unique
position. The `nth` contract requires a unique kind at every distance.
At distance one this kind matches the next parser token even with the
offset adjustment. Changing the prediction distance to two broke the proof.

The same proof module gives both directions for each transition. `restart`
reconstructs the reset state from the inspected raw tokens. `skip-exact`
and `emit-exact` use that selection, the minus adjustment and the specified
state update. Weakening agreement on the adjusted token to agreement on its
kind broke the converse. `nth-exact` replaces each ordinary lookahead in a
prediction with a fresh raw walk from the preceding token’s end.
These statements concern the ordinary scan at any byte. The grammar still
specifies where a regex, template or JSX rescan ends.

[PredictionProof](specs/PredictionProof.antt) shows that the actual
`starts_variables` result is the only one admitted by the prediction
rules for that input and loop context. The proof follows both advances
through `await using` and the single advance through `using`. In a
plain `for` header, `using of` starts a declaration exactly when the
next token is `=`, `;` or `:`. Weakening that test to a one-way
implication broke the binding proof.

The same module proves uniqueness of `starts_declaration` for every
parser state. Each token determines whether to skip a modifier, accept
a declaration or decline it. This includes the second lookahead after
`export type` and line breaks following modifiers. Two completed scans
follow the same advances to the same stopping state, where the final
action determines their answer. Allowing `static` to accept immediately
as well as advance broke the action proof.

[TerminalProof](specs/TerminalProof.antt) proves that each of the 11
terminal contracts in [the inventory](rules.tsv) determines the full
next state and status, including errors, for fixed arguments. This
covers contextual and ordinary names, property, module and attribute
names, entity names on both sides of a dot, mapped modifiers, JSDoc
paths, class field and type member endings. The same holds for
`expect`, `ident`, semicolon insertion and optional token emission.
Two JSDoc path scans must stop at the same delimiter or end of input.
The proof also covers offsets already past the source, which cannot
advance. Leaving the missing-name diagnostic unconstrained at EOF
broke uniqueness. These results still require the caller to choose
the correct input state, mark and context.

The rollback proofs for speculative arrow and type argument parsing use the
prefix theorem and list extensionality. Declining an arrow or type argument
list restores every field, including every saved node. The
[speculation proof](specs/Types.antt) also requires an opening `<` or `<<` to
attempt a list. A syntax failure rolls back. The expression parser commits a successful list
exactly when the instantiation follow rule succeeds. Base expressions
now use this same rule. The older unconditional mode is still present in
the internal helper and has no callers. Function-type lookahead preserves the complete parser on
both Boolean results and exhaustion. The [prediction rules](specs/Prediction.antt) cover
the opening token, immediate decision for an empty list or a rest parameter,
a finite sequence of advancing modifier scans that stops at a second static,
and the name or binding pattern and its following tokens. When the decision
uses a pattern, the [function probe](specs/Signatures.antt) requires the
binding derivation before rollback. Using the restored position as the end
of a failed binding broke that proof. The type grammar retains the run on a
positive or negative prediction and on depth exhaustion. A successful
pattern has an array or object root with the correct span. Computed names
and initializer expressions are linked to the recursive grammar through
[the binding rules](specs/BindingRules.antt).

[Lib.antt](proofs/Lib.antt) includes the induction step for appending a token.

| Specification | What is checked |
| --- | --- |
| [Ascii](specs/Ascii.antt) | ASCII predicates, maximal digit, identifier continuation and space runs, CR, LF and CRLF widths |
| [Tokens](specs/Tokens.antt) | Total raw tokenization, positive progress, contiguous nonempty spans covering the entire input exactly once, at most one body token per byte and one final empty EOF. Also Unicode line widths, merge marker recognition, comment line testing, significant-token bounds and the first matching JSX attribute quote |
| [Quoted literals](specs/Quoted.antt) | A finite sequence of ordinary bytes and escape steps starts after the delimiter. Each escape advances over the following byte and over LF after CR. Endings distinguish a closing delimiter, a substitution opener, a line break in a string, a final backslash and EOF. [Paired scans](specs/QuoteProof.antt) agree on kind and span even when the tagging modes differ. With identical modes the entire token is unique. Requiring unconditional diagnostic equality broke the proof at the stop position. Raw lexing and rescanning at a right brace both require this scan. Invalid escapes are suppressed when rescanning a tagged template or a simple template literal type. Given an ordinary scan of the current token, [TemplateEmission](specs/Grammar.antt) requires the parser to emit a token scanned in the requested mode. Skipping a clean retry is justified by induction over escape steps. Keeping the original offset on retry broke the emission proof |
| [Escape validation](specs/Quoted.antt) | Hex digits have exact values in both letter cases. A braced escape consumes a maximal hex run, accumulating until the value exceeds U+10FFFF. Fixed forms check two or four digits. Each escape retains any earlier issue and otherwise records the specified code and byte for decimal escapes, incomplete digits, overflow and missing braces. [Issue](specs/QuoteProof.antt) requires the unique outgoing code and offset. A clean result requires a clean incoming state and preserves its offset. Requiring only code 1125 for a short escape missing a digit broke uniqueness. In tagged mode the quote scanner can report an unterminated literal or trailing backslash, with escape validation suppressed |
| [Lexeme](specs/Lexeme.antt) | Every raw token has a derivation from its starting bytes. The rules fix the punctuation choice and width, line terminators, shebang position, EOF and selected errors. [Comments](specs/Comments.antt) proves unique tokens for comments, shebangs and merge markers by the first delimiter or EOF, including error 1010. Ending a block comment one byte early broke the scanner proof. [Whitespace.Exact](specs/Whitespace.antt) proves a unique end for maximal ASCII groups alternating with decoded wide spaces. A leading U+0085 forms a separate token. Letting it join the ordinary run broke the proof. A digit or a point followed by a digit requires a full numeric derivation. Names require a scan derivation. Ordinary names use the keyword table directly or after escape processing. Each significant scan has a finite trace of skipped trivia, and its line flag records a line terminator or a multiline comment containing one |
| [Digit runs](proofs/Numbers.antt) | The first decimal run stops at the first other byte. Each further step consumes a digit below the radix or an underscore. A forbidden leading underscore or a separator without a following digit or underscore gives 6188 there. A doubled separator otherwise gives 6189 at the second underscore. An existing issue wins. The loop ends at EOF or before a byte outside both classes. Reporting 6189 at the first underscore broke the loop invariant. Two complete runs from the same state must agree on their end, code and diagnostic position. A prefix either keeps the original issue or introduces 6188 or 6189 when none was present. Allowing an early stop at an underscore broke uniqueness |
| [Radix prefixes](specs/Numbers.antt) | With a third byte present, a leading zero and either case of `x`, `o` or `b` select base 16, 8 or 2. A missing digit run gives 1125, 1178 or 1177 respectively. A following `n` changes the kind and extends the token by one byte. The full raw token is unique under this prefix condition. Substituting base 8 for hexadecimal broke the number dispatch proof |
| [Leading zero before a digit](specs/Numbers.antt) | After the leading zero the scanner consumes a maximal sequence of octal digits. If no decimal digit follows, that is the whole token with 1121 at the start. Otherwise the scanner consumes the decimal run and any fraction and exponent, with 1489 at the start. Giving a later separator or exponent problem priority over 1489 broke the number proof. |
| [Decimal numbers](specs/Numbers.antt) | A decimal point at the start or after the whole part requires a fractional digit run. An exponent begins with `e` or `E`, skips one optional sign and requires a digit run. An empty exponent reports 1124 at the first expected digit unless an earlier issue wins. Moving that diagnostic to the start of the literal broke the exponent proof. A decimal BigInt suffix requires both the point and exponent to be absent. [Power uniqueness](specs/NumberProof.antt) fixes the fraction and exponent flags, end byte, diagnostic and offset given the initial byte position and leading-zero mode. Dropping the offset requirement for a missing exponent broke this proof |
| [Numeric suffixes](specs/Numbers.antt) | After an optional decimal BigInt suffix, a following identifier starting with `n` and measuring one UTF-16 code unit after escape processing is consumed and reports 1352 for scientific notation without a decimal point or 1353 otherwise. This error is at the literal start. An ordinary adjacent identifier reports 1351 unless an earlier error was recorded. Non-ASCII names require the identifier derivation. Swapping the two BigInt diagnostics broke the helper proof. The compiler drops literal text before a braced escape while scanning this suffix. The proof requires the first such escape to end the identifier and represent a single UTF-16 unit for this special case. A preceding fixed-width escape disqualifies it. Allowing U+10000 as a single unit broke the width proof. The [number entry contract](specs/NumberProof.antt) requires a derivation and equality with every other derivation at the same byte, including kind, span, diagnostic and offset. The proof covers all four numeric alternatives. Moving 1121 to the end of the token broke both this contract and the leading-zero rule |
| [Name scanning](specs/Identifier.antt) | After an optional private marker the first character and each subsequent non-ASCII character or escape must satisfy the corresponding identifier predicate. Each accepted piece is followed by a maximal ASCII continuation run. The stopping rule requires EOF, an invalid continuation or a zero-width escape. A missing first character gives 1127 and consumes one decoded character from the token start. The first accepted escape with a diagnostic fixes its code and offset. [NameProof.Exact](specs/NameProof.antt) requires the unique whole token for every input to the name scanner. The proof compares each character, intervening ASCII run and stop decision. It covers keywords, private names, malformed first characters and competing escape issues. Moving the offset to the start of that escape broke the loop proof. Allowing a later piece to lower the stored offset broke uniqueness |
| [Keyword spelling](specs/Keywords.antt) | For each of the 84 keyword kinds the specification requires the exact byte count and each byte from TypeScript 5.9.3’s spelling table. The identifier fallback rules out every spelling. `Keywords.unique` proves that any two classifications agree. Its auxiliary index distinguishes genuine spellings by length and bytes 0, 1 and 3. It need only work on proven keywords. Reading byte 2 in place of byte 3 broke the proof for `default`. The implementation uses the reverse mapping from kind to text. Only accepted escapes put a name on the escaped path. Changing `break` to `bleak` broke both the hit and fallback proofs. Replacing the scanner’s ordinary keyword lookup with an unconditional identifier broke the name proof |
| [Escaped keywords](specs/Identifier.antt) | A spelling consists of committed escapes and a trailing literal run. A fixed escape or the first escape retains the preceding run. A later braced escape discards it. Oversized committed spellings and non-byte escape values return an identifier. A long pending run can still be discarded, so it only counts at commitment or at the end. Each commit in the grammar now requires a positive escape width within the word, a value at most 255 and room for the byte. The final classification requires a total of at most 12 bytes. [Spelling.Exact](specs/Spelling.antt) requires one classification for the entire escaped spelling. Each derivation reaches the same first backslash, decodes the same escape and either rejects it or continues with the same bytes. Allowing the oversized branch at exactly 12 bytes broke the proof. Reversing the test for the first escape broke both the length rejection and the loop proof |
| [Identifier](specs/Identifier.antt) | [Utf8.Exact](specs/Utf8.antt) requires the unique scalar and width for every input and offset. A well-formed sequence determines the leading byte class and all continuation bytes. Calling an exact fit at EOF a truncated sequence broke the proof. Truncated sequences, invalid continuations, overlong encodings, surrogates and values above U+10FFFF return U+FFFD and advance one byte. Binary search agrees with interval membership under the sorted-table premise. AnTT discharges that premise for the 658 start and 765 continuation intervals. The implementation uses Unicode 15.1 data. The [specification tables](specs/Tables.antt) come from independent enumeration of the pinned compiler predicates. The membership proof checks agreement with both compiled tables |
| [Identifier suffixes and escapes](specs/Identifier.antt) | A suffix consumes the maximal run of identifier parts with hyphens allowed in JSX mode. For fixed and braced Unicode escapes, [Escapes.Exact](specs/Escapes.antt) requires the unique value, width and diagnostic, including 1126 and 1199. The proof uses monotonicity of the hexadecimal accumulator to rule out a normal stop after overflow. Treating U+10FFFF itself as overflow broke the proof |
| [Names](specs/Names.antt) | Identifier, literal property and module name recognition, leaf emission and rejection at the current token, accessor choice given lookahead |
| [Prediction](specs/Prediction.antt) | Looking ahead by n tokens has a trace of n significant scans. The contextual operand, declaration and variable predictions preserve the entire state. Private names on the same line can start contextual await and yield operands. Each result follows the corresponding token and line tests, including when `let` is a declaration and which followers make `of` a binding after plain `using` in a loop header. The instantiation follow rule specifies the decision after a closing angle, including adjacent equals signs, binary operators, newlines and import lookahead. The type argument prediction follows a finite sequence of opening parentheses and tests the resulting token, including lookahead for a numeric literal after a minus and contextual restrictions on bare `await` and `yield` |
| [Modifier prediction](specs/Prediction.antt) | A single modifier requires the appropriate following token and line flag. Separate conditions cover static, const enum, export type, export default, abstract class and async function. The same tests drive the declaration and signature parsers |
| [Modifier lists](proofs/Signatures.antt) | Class members use the shared list parser with two extra rules. A same-line target allows `const` and `static` before an opening brace stays available to start a block. Declarations, parameters and object literals use ordinary mode. The loop admits leading decorators, modifiers, trailing decorators and a final modifier group. It stops before a second static or another decorator after the final group. The prefix proof records whether it consumed `async`, `export`, `default` or any decorator. Each modifier emits its token and each decorator requires a depth check, an at sign and a decorator chain derivation for its operand. A failed decorator or stalled step aborts the list. The loop invariant now retains a recursive chain run for every completed decorator and the final failed or stalled attempt. Specifying ordinary chain mode only for failed operands broke the error proof. The list contract alone does not ensure its callers retain those runs |
| [Index prediction](specs/Prediction.antt) | Up to three significant tokens after an opening bracket distinguish an index signature from a computed property. The rule covers empty lists, rest parameters, modifier and name pairs, colons, commas and optional parameters, including context restrictions on `await` and `yield` |
| [Diagnostic after minus](specs/Grammar.antt) | When advancing over a minus token, a following diagnostic 1121 moves to the start of the preceding UTF-8 character. The proof checks a backward scan over continuation bytes and preservation of the scanned token’s other fields. All other combinations keep the scanned token. Raw token spans are unchanged |
| [Grammar](specs/Grammar.antt) | Whole-state transitions for skipping, emitting, finishing, expectations, semicolon insertion, identifiers, literal property and module names, and type member separators. The initial token and each ordinary advance have a Lexeme.Look derivation for the next token and newline flag |
| [Statements](specs/Statements.antt) | Root forms, first subtree index and first and last byte boundaries for successful statements and declarations. Unambiguous control and jump keywords constrain the root kind. Depth exhaustion, empty statements and 31 invalid starts have full transitions given lookahead. The file proof selects the file context, which requires a different diagnostic for a misplaced `default` than a block does. The label rule for break and continue specifies identifier emission and diagnostic priority for reserved words, private names, contextual await and yield, and other invalid starts. Declaration and variable lookahead restore the complete input state |
| [Block derivations](proofs/Blocks.antt) | A block consumes its opening brace, zero or more advancing child statements and its closing brace before appending the parent. Failures cover either delimiter, a rejected child or stalled progress. The inductive statement rule requires the same derivation for nested block statements. Other children use their current statement contracts |
| [Statement selection](specs/Statements.antt) | Within the depth bound each call exhibits a specialized alternative or an expression derivation. A specialized branch needs an invalid start, a fixed statement keyword or delimiter, an import or declaration head, or a positive variable prediction followed by a variable statement. An expression requires negative predictions for applicable contextual declarations and variables. In that branch `import` must precede `(`, `<` or `.`. The chosen branch carries the file flag. An invalid start specifies the diagnostic and unchanged state after entry. A semicolon emits an empty statement. Every other branch requires a child run on success and failure |
| [Expression statements](proofs/Control.antt) | The sequence permits `in`. After restoring the enclosing flag, the parser recognizes a label exactly when the last node is an identifier and the next token is a colon. After the colon it requires a run for the body, including a failure. A restricted modifier starting an expression body incurs a depth check. An otherwise unterminated identifier starting with the token `declare` closes the statement without consuming the next token. Other expressions require a terminator. Missing terminators after identifiers have distinct errors for `let` and `is`. The file and nested statement proofs require this rule on the expression branch. Every assignment operand has a linked run |
| [Declaration modifiers](specs/Prediction.antt) | Lookahead uses a separate parser with an empty arena. Every skipped prefix has an advancing scan step. Static and export can cross lines. The other modifiers require a same-line follower. Declare followed by type commits immediately. The final decision accounts for the declaration keyword, an import or export form, a resource binding or failure. Six restricted modifier starts followed by a same-line name require a declaration in a list. A required body instead permits an expression there, subject to the depth guard |
| [Contextual declarations](specs/Prediction.antt) | Unmodified type aliases and interfaces require a same-line contextual name, and modules and namespaces also allow strings. Global tests for a brace, an ordinary identifier or export even across a newline. If no declaration starts, the parser tries an expression and label before diagnosing a missing or invalid name at the following token. Spelling suggestions remain incomplete |
| [Module keyword lookahead](specs/Statements.antt) | Lookahead past `import` and `export` uses a trace of significant tokens. If the follower cannot begin a declaration or an import expression, the keyword triggers 1128 in a statement list, 1109 in a required body and 1129 within a switch clause. Export lookahead uses declaration prediction. The static import branch requires the import derivation below. The declaration branch can reach an export after modifier parsing |
| [Required statement bodies](specs/Statements.antt) | When a control or loop body is required, 31 invalid starts give 1005 for `catch`, `finally` or an arrow and 1109 for the other 28, subject to lexical error priority. Invalid module starts also give 1109. Other starts require the recursive statement relation. A label uses the same helper after its colon |
| [For statements](specs/Loops.antt) | Initializers disallow `in` and require the declaration prediction followed by a variable list, expression sequence or empty clause. After the initializer, `in` is enabled. Classic loops need two semicolons. The `in` form requires a sequence and the `of` form requires an assignment operand. An await token forces `of`. Before the closing parenthesis the parser restores the outer flag. Invalid body starts have their own diagnostics. Header runs include a variable list or expression initializer when present, each test and increment, and the right operand of `in` or `of`. A completed header and closing parenthesis require a body run, including on failure |
| [Switch statements](proofs/Switch.antt) | After the discriminant and opening brace, two loop invariants require an advancing prefix of clauses and an advancing prefix of recursive statements in each clause. A case expression allows `in` and ends at a colon. A default header requires the colon immediately. Both loops can fail on a rejected child or stalled iteration. The clause grammar distinguishes selected invalid statement starts from a missing clause header. Each statement step requires a nested-mode statement run |
| [Try statements](proofs/Control.antt) | Every try consumes a block and requires catch or finally. An optional parenthesized catch binding must derive a variable with definite assignment disabled. A catch clause appends its own node after its block. An optional final block follows. Failure includes a missing handler, a binding or delimiter error or a failed nested block. All three blocks require recursive runs. A catch binding requires its variable run even on a failed binding, closing parenthesis or catch block |
| [Control statements](proofs/Control.antt) | If, while and with have a parenthesized sequence followed by a recursive statement. An if consumes an else exactly when present after its first child. A do statement takes the child first, then while, a condition and an optional semicolon. All conditions, including the switch discriminant, allow `in` and restore the enclosing flag before checking the closing parenthesis. Failures cover each condition, delimiter and child |
| [Jump derivations](proofs/Jumps.antt) | Break, continue, debugger, return and throw use the label, sequence or empty operand selected by the keyword and lookahead. A line break after throw emits a zero-width identifier. Each expression operand has a sequence run, including failed expressions and successful operands followed by a missing semicolon. A successful operand requires the semicolon rule before the parent can be emitted |
| [Arrow lookahead](specs/Arrows.antt) | A trace accounts for the head token, optional async modifier and line break, a simple parameter or a signature attempt, and whether a missing arrow must be reported. A definite parenthesized head commits to a signature, including its errors. After a successful signature, a following block also forces an error if the arrow is missing. Success requires emitting the arrow token. A declined attempt restores the entire input state. In TSX an angle must pass the generic lookahead to commit to a signature. A negative decision restores the input without trying the signature. A compound attempt retains the signature run up to the actual position before rollback or arrow emission. This includes failed signatures. The signature in turn retains the generic list, parameter list and return annotation runs it attempted. The recursive agreement theorem determines the probe result and final state |
| [Assignment derivations](specs/Assignments.antt) | Every `parse_expr` call must exhibit a depth error, a yield, an arrow probe error, an arrow function or a binary parse at minimum precedence 1 with its continuation. A failed arrow choice requires a failed probe or a committed body error. Every binary path requires a declined choice returning to the state after depth entry, even on failure. Conditionals derive both arms recursively, allow `in` in the middle and restore the flag before the colon. An assignment checks the left root, emits the operator and parses the right operand recursively. Each outcome explains the enclosing node or propagates a specific error. Left-hand-side semantics remain partial |
| [Arrow bodies](proofs/Assignments.antt) | The probe must commit before `parse_expr` can choose an arrow. Its body sets the chosen async flag and clears the generator flag. It rejects four statement keywords, parses a block with `in` enabled or requires another assignment derivation. Success restores all three flags and appends the arrow root. The full set of invalid starts is still open |
| [Links](specs/Links.antt) | A run is an inductive tree with a local derivation and a smaller run for each required child. Its root determines each child's input, output and outcome. Each expression statement needs a sequence run for the state before restoring its enclosing `in` flag. Each additional operand needs the previous sequence prefix and the recursive assignment derivation for that operand. A block requires a run for each statement, including a failed last statement. A nested block recursively carries the same proof. Assignment links descend through a yielded value, a right operand, both branches of a conditional, and either form of arrow body. An arrow block in turn requires each nested statement. A binary operand starts at minimum precedence 1 after the depth check and arrow probe. The proof follows its unary and chain runs through grouping, index expressions, nested constructors, collections, calls and assignment operands of object properties. Control conditions and bodies, switch clauses, variable lists and their initializers also require runs |
| [Sequence derivations](proofs/Sequences.antt) | Success starts with one assignment expression, emits each comma leaf and appends a left-associated binary parent after each right operand. Failure propagates an operand diagnostic or a progress failure. The loop carries a linked derivation for the prefix, including the assignment proof for every successful or failed operand |
| [Grouped expressions](proofs/Sequences.antt) | A group requires a recursive sequence run with `in` enabled, propagates sequence errors and restores the outer flag before checking the closing token. A property name is either a literal property or an opening bracket and a group ending in a closing bracket. Only a successful group produces the computed property parent |
| [Decorated expressions](specs/Methods.antt) | A primary beginning with `@` requires a modifier derivation. A class after those modifiers enters with a depth check. On success the class expression spans the decorators. A missing class produces 1109 at the previous token end. The error rule prioritizes that position over a later 1003, 1005 or 1109 from the modifier list when no class follows. The expression requires a recursive modifier run with its original outcome, even when the class diagnostic takes priority. The class run uses the original mark |
| [Primary expressions](specs/Atoms.antt) | The first token and one shared lookahead select the primary alternative. An async function expression requires a same-line function keyword, including across comments. Direct literals must emit exactly one leaf of the given kind. Constructor targets permit bare `super` and reject a direct `import` with 1109. Elsewhere `super` has a restricted follower. Dropping the constructor flag when calling the primary parser broke the chain proof. The 31 constructor cases include nested targets and parenthesized imports. Meta-properties skip the keyword and dot and require an IdentifierName. A private spelling in this position emits an identifier node. A missing name at EOF gives 1003 at the end of the dot, even before trailing trivia. Invalid identifier rescanning remains open. A parenthesized expression carries the group and its recursive sequence run. Unsupported starts, generator yield and async await in primary position require 1109 subject to scanner errors. The linked rules require the corresponding rescan or child runs through termination or failure |
| [Left-hand-side chains](proofs/Atoms.antt) | Each chain starts with a primary derivation. Success requires its span, root category, first-token constraints and restored depth before any suffix. Both success and failure preserve the original nodes. An initial decorator requires a class expression root on success. Requiring a function expression there broke the proof. A decorator chain can consume a bracket for indexing only directly after `?.`. Otherwise the bracket remains available for a computed member name. Unary operands and heritage chains admit ordinary brackets. Every iteration requires an advancing suffix. A dot or optional name requires the identifier transition, brackets require a nonempty group, and a non-null assertion requires a same-line exclamation mark. Other suffixes require the call and type argument rule. A final step must stop the chain. Failure records a primary, suffix or progress error. The loop retains sequence and argument runs at every step. A `new` primary requires a nested chain run in constructor mode with heritage mode disabled and the enclosing decorator mode preserved. The receiver proof covers private names on inherited optional chains. Some constructor cases remain open |
| [Item starts](specs/Atoms.antt) | Object properties, array elements and ordinary arguments have different start sets. The prediction tests whether `in` is allowed for a binary operator and inspects the token following `import`. An invalid start gives 1135, 1136 or 1137 according to the list kind, subject to scanner errors |
| [Argument and collection lists](proofs/Atoms.antt) | The opening delimiter must match the requested closer. Calls allow `in` and arrays and objects keep the incoming flag. Each advancing iteration needs a valid item followed by a comma. A hole adds a zero-width node at the preceding end. A spread requires an assignment operand and adds a parent only on success. A last item may omit the comma. The list restores its incoming flag before checking the closing delimiter. Primary expressions, calls and constructors require these list derivations, including errors. The list proof also requires a recursive property run for each object member and an assignment run for each array or argument expression, including a failed last element. The primary and call proofs retain these runs, including the argument list of a constructor when present |
| [Object properties](specs/Methods.antt) | Spreads consume an assignment with the incoming `in` flag. Other members allow `in` for their modifiers, name and body and restore the enclosing flag on success. A getter or setter requires a name and a method with both flags cleared. Ordinary members allow a generator star and optional question and exclamation marks. Method parameters and bodies inherit the selected async and generator flags. Only a contextual name without a colon qualifies as shorthand. A spread, default value or colon value requires an assignment derivation, including failures. The property proof requires recursive runs for these assignments and for methods and accessors through their blocks. Each non-spread property requires the modifier run. Each name attempt requires a run, including failed names, computed key expressions and names before a missing colon. Swapping the two states of a successful key broke the proof |
| [Calls and type arguments](specs/Atoms.antt) | A heritage clause with an opening angle requires the argument list directly. Every other expression tail carries a speculative run. A trial requires the argument derivation at its actual stop, including a rejected or later discarded list. Substituting the restored state for that stop broke the rollback proof. The resulting token determines whether to require a tagged template, complete a constructor, consume call arguments, reject a missing optional call or build an instantiation. The ordinary stop case restores the input state. A property access after instantiation fails with 1477 at the opening angle, including an optional access followed by a name. An optional chain directly after constructor type arguments fails with 1209 at the question dot, subject to lexical error priority. The linked proof includes speculative type runs and the expression children selected by the chain |
| [Template expressions](specs/Links.antt) | Primary and tagged templates require a run in the corresponding escape mode. Every substitution has a sequence run with the restriction on `in` lifted. The original flag is restored on success and failure. Each continuation requires a rescan from the right brace, a span and progress. A tail closes the expression |
| [Regular expressions](specs/Atoms.antt) | Given a slash or slash-equals token, rescanning tracks backslash escapes and bracket classes. An unescaped slash outside a class ends the pattern and a maximal identifier suffix determines the flag span. The parser emits node 14 or rejects an unterminated pattern at a line break or EOF |
| [JSX names](specs/Jsx.antt) | Identifier expansion checks for escapes in the initial token and after hyphens. A standalone tag head can be `this`. A namespace requires two names around a colon and appends node 296. Each dotted tag component checks the name after the dot and appends node 212 at the original mark. Attribute names exclude dotted paths |
| [JSX containers](specs/Jsx.antt) | After trivia a quoted attribute uses the ordinary token. An adjacent quote requires a raw scan to the first matching delimiter or 1002 at EOF. Expression containers allow an empty body or a sequence, with an optional spread token only in children. A spread attribute requires the ellipsis and a sequence. The proof retains the child run even on error. For a missing value at an ordinary token, a syntax error preceding a lexical error takes priority. An equal offset preserves the lexical error |
| [JSX lists](specs/Links.antt) | Every attribute is a spread, a bare name or a name with an initializer. The loop retains expression runs and requires progress before the next item. Child lists require forward movement of the source cursor. They finish at a raw `</` or record an error, including unfinished expressions at EOF. Every direct nested element in a child or an attribute position requires a recursive element run |
| [JSX text](specs/Jsx.antt) | Each text node ends before the first `<` or `{` and skips leading whitespace within that range. The scan records the first stray `}` or `>` and handles a following conflict marker. EOF takes priority over a text issue |
| [Closing tags](specs/Jsx.antt) | The closing rule consumes two bytes before skipping trivia. Fragments require a closing angle. Named tags compare the opening and closing component counts, kinds and identifier bytes. The opening range comes from the arena lengths before and after the opening tag name. Recovering a missing child end tag remains open |
| [JSX elements](specs/Jsx.antt) | At update precedence a TSX opening angle requires one token of lookahead. A fragment opener or a name token requires a recursive JSX run. A malformed opener requires 1109 at the angle subject to scanner errors. The run selects a fragment or named tag. A named tag followed by an opening angle requires the recursive type argument list, even when the attributes or closing delimiter fail. A rejected list must yield the original diagnostic before JSX recovery. Substituting the recovered error broke the proof. It appends a self-closing node after `/>`, or an opening node, children, a matching close and the enclosing element or fragment. The depth check, missing delimiters, type argument errors and malformed names have failure cases |
| [Expression roots](specs/Roots.antt) | Successful primary, left-hand-side, unary, binary and assignment expressions and comma sequences add a root in the corresponding category with the input mark and final end. Primary token constraints cover literals, grouped expressions, imports, templates, regex and JSX. A successful sequence stops off comma |
| [Unary](specs/Unary.antt) | Recursive prefix and postfix selection, contextual await, angle assertion delimiters, exponentiation restrictions and diagnostics 17006 and 17007. A plain or postfix operand or a rejected left-hand side requires a chain run in ordinary mode. Prefix updates also require an ordinary chain run. Other prefix operators require a recursive unary run, even when the operand fails or the following exponent is disallowed. Angle assertions require the projected type derivation after the opening angle. The proof retains the failed type or the successful type before a missing closing angle or rejected operand |
| [Binary](specs/Binary.antt) | Every successful precedence climb has a finite derivation. It starts with a unary operand, applies eligible operators and type conversions, and stops on an ineligible lookahead. The loop retains the run of its initial unary operand and a recursive run for each right operand at the specified threshold, including a failed operand. Failure records depth exhaustion, a rejected unary or type operand, failed precedence recursion, or a stalled cast or infix step. Each `as` and `satisfies` requires the projected type derivation starting after the operator, including type errors and stalled steps |
| [Type arguments](proofs/Arguments.antt) | Splitting a nonempty `<<` changes only the token kind and end. After the opening angle, every additional comma requires a predicted and parsed type and forward progress. A missing delimiter, rejected type or stalled step explains failure. Empty and trailing-comma lists reach the same closing-angle check. The list proof carries a projected recursive derivation for each attempted type. This includes a failed item after a successful prefix, a stalled step and the final argument before a rejected delimiter. Reversing the states for completed and rejected items broke loop preservation and the failure proof |
| [JSDoc functions](specs/Types.antt) | When `function` is followed by an opening parenthesis, the base rule requires an advancing sequence of parameter derivations separated by commas. It permits a trailing comma. The closing parenthesis must precede the return annotation and function node. Each comma preserves the parameter runs. The base type carries them through a final parameter or a trailing comma, then retains the return annotation run. Errors retain the runs attempted before each failed delimiter, parameter, progress check or annotation |
| [Non-null prefixes](specs/Links.antt) | A leading exclamation mark consumes a depth unit or fails with 2321 at the next token start. The inner parse must satisfy the base rules and, on another exclamation mark, carry the same derivation recursively. Success restores depth and closes a non-null node. An unmatched token at a base type start leaves the entire state unchanged and requires 1110 or the scanner error |
| [JSDoc parameter types](specs/Types.antt) | An invalid start gives 1138, subject to scanner errors. A parameter starts with a type or one of six additional tokens. A receiver must emit a name and consume a colon. A module namepath or a value must follow, and only success closes the parameter. For a value parameter, the optional rest token precedes a type or predicate. Each parameter requires a value run after any receiver unless a module namepath starts there. The run carries the recursive type obligations of the return rule, including on failure. Successful parsing wraps a variadic value before an optional value. Both use the same starting mark |
| [Namepath boundaries](specs/Tokens.antt) | From the end of the first ordinary token after `module`, a raw path extends to the first comma, right brace, space, tab, vertical tab, form feed or end of input. The prefix contains no earlier stop byte. Horizontal whitespace triggers 1005 at that byte. The other endings produce a namepath node, including an empty path before a comma, right brace or EOF |
| [Rescanned types](specs/Types.antt) | A combined `*=` emits the star node ending at the next byte and leaves the equals sign for the next scan. A single or doubled question mark restarts lookahead one byte after its start. Six delimiter kinds select the unknown type. Other followers require a recursive type run from the new lookahead with conditional types enabled, including under non-null prefixes and on failure. Success adds a nullable wrapper |
| [Literal types](specs/Types.antt) | A literal leaf is wrapped by a LiteralType. After a minus, the next token must be a number or bigint. The parser wraps that leaf in a PrefixUnaryExpression before closing the type, using the minus as the start of both nodes. Otherwise it restores the whole parser and reports 1110 at the minus, subject to scanner errors |
| [Template literal types](specs/Grammar.antt) | A head starts a sequence of typed substitutions. Each successful substitution requires a closing brace, a rescan and a TemplateLiteralTypeSpan. A middle must advance before another substitution. A tail closes the type at its original mark. Separate cases cover child errors, missing braces and stalled progress. The loop carries a recursive type run for every substitution, including a failed final child. Reversing the input and output states of a middle substitution broke the loop proof |
| [Parenthesized and receiver types](specs/Types.antt) | A parenthesized type needs a type entry and a closing parenthesis before its wrapper. A `this` type emits one leaf. Only a same-line `is` consumes a child type and wraps the result as a predicate. A failed child or delimiter retains its state and diagnostic. Both forms require recursive runs for their child types. Moving the end of the inner run past the closing parenthesis broke the proof |
| [Type expression](specs/Unions.antt) | Type entry and the expression body have one recursive derivation. After the depth check an expression requires either a callable or an ordinary union derivation. A conditional requires the enabled mode, no intervening line break and `extends`. The bound needs a recursive body with conditionals disabled. After the question mark and colon both branches require recursive entries with conditionals enabled. Every failure follows the same prefix up to the failed child or delimiter. Success appends a ConditionalType over the entire check and branches. Signature children still use weaker type contracts |
| [Type derivation projection](specs/Links.antt) | The `typed` goal carries the recursive type grammar with its conditional mode, both parser states and the result. The proof projects each base derivation, operator, suffix, separated list and conditional branch. At object leaves it carries the expression runs required by ordinary and mapped member lists, including rejected members. Dropping the mapped member evidence broke the proof. Import types retain the expression runs for attribute values through references, queries and nested type rules. Dropping this evidence from the import projection broke the proof. Forcing the mode to true broke the projection |
| [Union and intersection lists](specs/Unions.antt) | A union is a bar-separated list of intersections. An intersection is an ampersand-separated list of guarded operands. Both can take a leading separator. Each subsequent separator commits an element and requires progress. Success takes a final element and wraps the whole list exactly when a separator was present. Failure needs a failed element or a stalled step after a separator |
| [Union and intersection constituents](specs/Unions.antt) | After a separator the grammar requires negative function and constructor lookahead before an operand. The enclosing type run keeps the binding trial on both outcomes of a function probe, including rejection with a depth error. This also applies to the initial probe before a union and to conditional branches. An unparenthesized signature gives 1385 or 1386 after a union separator and 1387 or 1388 after an intersection separator, at the end of the preceding token. Other cases require an operand derivation |
| [Function and constructor types](specs/Signatures.antt) | When depth permits, type dispatch requires a callable derivation or negative constructor and function lookahead. A constructor takes an optional abstract modifier and requires `new`. It bypasses the function probe. A function type retains the probe through generic parameters, parameters, the arrow and the return type. If the probe tries a destructured parameter, its run keeps the binding result before rollback. Requiring that every attempted binding succeed broke the proof. Both kinds need generic and parameter lists in the incoming conditional mode, then an arrow and a return type or predicate. The enclosing run keeps both lists even on a missing arrow. Forcing the generic list into conditional mode broke the function type proof. It requires a recursive type run with conditionals enabled for an ordinary return or for the type after `is`, even when that type fails. Failures preserve the rejected child or delimiter. Success appends the chosen node with the original mark and restores the depth |
| [Type operands](specs/Modules.antt) | A leading `keyof`, `unique` or `readonly` takes one level of depth and requires a recursive operand in the same conditional mode. A leading `infer` requires the inference rule. Every other start requires the base contracts in [Links](specs/Links.antt) followed by a finite sequence of advancing suffixes. Each suffix wraps the whole operand. A failed index, a stalled suffix or a failing child accounts for failure. Success requires a stopping lookahead. Some base contracts still specify only the root, span and frame |
| [Inferred types](specs/Modules.antt) | After `infer` a contextual identifier is required. With `extends`, the trial parses a nonconditional type. A successful trial followed by a question mark in conditional mode restores the complete pre-constraint state, including the node arena. Otherwise it keeps the constraint. Success closes the parameter and then the inferred type. A failed trial propagates its diagnostic. All three trial outcomes need a recursive type body run with conditionals disabled. Requiring a rolled back run to end at the restored state instead of the actual trial endpoint broke the proof |
| [Postfix type lookahead](specs/Types.antt) | A line break stops postfix parsing. Otherwise an exclamation mark and opening bracket continue the type. A question mark continues it only when the next token cannot start a type. The lookahead restores the entire parser. Within brackets the same type-start test chooses between an array and an index type. Both require a closing bracket. The indexed branch requires a recursive type run with conditionals enabled, including when that child fails or the closing bracket is missing. Each postfix step retains the previous runs. Moving the child endpoint to the state after the bracket check broke both proofs of a successful child |
| [Tuples](proofs/Arguments.antt) | A base type starting with an opening bracket requires a tuple derivation. Each comma step carries the earlier members and a proof of the next member, and makes progress. The type run retains all their child types, including a rejected final item. The list ends with an optional last member and requires a closing bracket. A successful close appends node 190. Failures cover a child, stalled progress and a missing closing bracket |
| [Tuple members](specs/Types.antt) | Only a type argument start can introduce a tuple member. The label test looks past an optional ellipsis for an identifier name and a colon, with an optional question mark before the colon. This permits a private name after ellipsis, while a leading private name fails before the label test. A labeled member consumes these tokens and a tuple value, then appends node 203. An unlabeled one returns the tuple value directly |
| [Tuple values](specs/Types.antt) | A leading ellipsis wraps the whole child in a rest node. An ordinary value changes only the last node’s kind to 191 when the child root is a nullable type and the first token was neither `?` nor `??`. Every other ordinary result keeps the child state. Both branches require recursive type runs, including on failure. Requiring the child to produce the rewritten root broke the proof |
| [Required type names](specs/Modules.antt) | When a base type is required, remaining identifier names including reserved words and private names must have a reference derivation. Primitive keywords other than `void` do so only before a dot. The `asserts` alternative depends on a same-line name. Bare `function` without parentheses builds a single identifier reference. Missing types at EOF report 1110 at the preceding end. These rules apply after type selection, which has separate lookahead |
| [References and queries](specs/Modules.antt) | The rule consumes optional `typeof`, then an import with a type argument in parentheses and optional options, or an ordinary name. Only imports allow omission of the qualifier. A type argument list must start on the same line. A query without import requires a single less-than token. The result uses 184, 187 or 206 and the original mark. The import parameter requires a recursive type run with conditional types enabled, followed by any options with linked attribute proofs. A generic suffix requires the type argument list run even if an argument or closing angle fails. Disabling conditionals in the implementation broke the import proof. Reversing the argument list states broke the reference projection |
| [Named imports and exports](specs/Modules.antt) | Type-only selection looks through up to two `as` tokens. Module names admit strings and private identifiers. The final import name excludes strings and reserved words and respects the enclosing generator and async flags. Each list item requires a derivation. A comma continues the list only with progress. A missing final alias at EOF reports the previous end |
| [Module sources](specs/Links.antt) | A leading string consumes one token. All other sources need a linked sequence including comma operands. Only a same-line `with` or `assert` introduces a list of attributes, with runs for its values. An external alias requires both parentheses around a module specifier. An internal alias requires a qualified entity with strict name checks |
| [Import declarations](specs/Modules.antt) | The phase lookahead separates modifiers from names. Only a non-deferred contextual name followed by neither comma nor `from` starts an alias. An ordinary clause consumes a default name, named bindings or a namespace and requires `from`. A side-effect import omits the clause. All ordinary imports require the source, attributes if introduced, and a terminator. The mark passed by the caller determines the final range |
| [Export declarations](specs/Modules.antt) | Assignments and re-exports enable `await`, including in attribute values. A wildcard requires a source. The name after `* as` can be a string or reserved word. After `as namespace` it must be a strict identifier. Success restores the ambient async flag and closes the declaration after its terminator. The declaration rule selects this branch when `export` remains after modifiers |
| [Qualified names](specs/Modules.antt) | The first token is a contextual identifier for import aliases or an identifier name for types. A missing first name at EOF reports the previous token end. Every dotted suffix appends kind 167 with the first name’s mark. After a dot, a newline followed by two names reports the dot end. A private suffix reports its own end. A dot before a single `<` ends the name without adding a suffix node. Callers still select the name mode and any following type arguments |
| [Import type options](proofs/Modules.antt) | When the caller requests options, they require a brace, `assert` or `with`, a colon and an attribute list marked at its own opening brace. Only an optional comma may precede the outer closing brace. Derivations preserve failures and expression runs inside the list |
| [Import attribute lists](specs/Modules.antt) | Every item starts with a string or identifier name, requires a colon and an assignment expression, then appends node 302. A comma permits another item. The closing brace appends node 301 with the caller’s mark. Failure covers either delimiter, an invalid name, a missing colon, a child error or stalled progress. Both success and failure require recursive expression runs. The caller still chooses the starting mark and keyword |
| [Type declarations](specs/Methods.antt) | After the keyword, EOF reports a missing name at the keyword end. Otherwise an alias rejects a line break before the name. Both forms require a contextual identifier and generic parameters when present. An alias consumes equals, a value and a terminator. An interface requires heritage and a type body, including their recursive expression and block obligations. Only successful parses append the declaration with the original mark. The generic list run begins after the identifier and survives errors in the list or declaration body. Starting it at the keyword broke the interface proof. The modifier run determines the flags and stopping position |
| [Alias values](specs/Types.antt) | At the start of an alias value, `intrinsic` emits one keyword token unless followed by a dot. All other cases require a recursive type run with conditionals enabled. The declaration keeps that run on a failed value, a rejected terminator and a successful alias. Disabling conditionals in the specification broke the alias proof. Ordinary base types beginning with `intrinsic` must produce a type reference on success |
| [Missing types](specs/TypeStart.antt) | When the next token is EOF or cannot start a base type, generic signature, union or intersection, a type entry cannot succeed. With depth available it stops in the entered state. EOF reports 1110 at the previous token end. Other impossible starts report 1110 at the token unless a lexical issue takes priority. The proof excludes signatures and inducts over each separated list to show even the first constituent must fail. Changing the invalid-base code to 1005 broke this proof |
| [Type entry](specs/Types.antt) | Type arguments, assertions and casts require the child to enter with async and generator flags cleared and return with the original flags. Depth exhaustion produces 2321 at the current token start. With depth available, `new`, `abstract new` and the function-type prediction select constructor, function or ordinary type parsing. Successful roots agree with that selection. Failures inside each selected body remain partial |
| [Predicates](proofs/Arguments.antt) | A return predicate starts with an identifier allowed by the current context and a same-line `is`. Otherwise the parser enters an ordinary type. At a primary type starting with `asserts`, same-line lookahead selects an assertion or a reference. An assertion emits its subject as an identifier or a this type and accepts an optional `is` clause. An asserted type requires a recursive run with conditionals enabled, including when that child fails. Invalid subjects and bare assertions have no child type. Requiring the child to end after the predicate node was appended broke both the return predicate and assertion proofs. Callers still have to supply the right context |
| [Parameter lists](proofs/Signatures.antt) | After an opening parenthesis or bracket, the list consists of zero or more advancing comma-terminated parameters and an optional final parameter, then the matching closing delimiter. Invalid starts produce 1390 for a keyword or 1138 otherwise, subject to lexical error priority. A parameter failure or stalled step aborts the list. Index signatures require a bracketed list, an optional type annotation and a member terminator. Method headers require a parenthesized list. The list preserves every parameter run on both exits. Moving an item’s endpoint past its comma broke loop preservation. Each annotation uses the conditional mode passed to the entire list |
| [Binding starts](specs/Signatures.antt) | A simple binding emits an identifier or fails with the diagnostic for a private, reserved or missing name, subject to lexical error priority. Object and array elements have distinct allowed starts. A comma in an array emits an empty omitted expression at the preceding end. Other successful elements produce binding element roots. |
| [Binding derivations](proofs/Bindings.antt) | Every pattern starts with an array or object delimiter, uses a finite list of advancing comma steps and an optional final element, then checks the corresponding closer. Defaults allow `in` and the loop restores the enclosing flag before the closing delimiter. Elements derive a hole, a rest or ordinary target, or a property name followed by shorthand or a colon and a nested binding. The loop preserves runs for each element. Object bindings retain the property name run, including computed expressions, even on a missing colon or a failed nested pattern. Defaults require an initializer run beginning just after the selected target. Moving the property and initializer starts broke three proofs |
| [Declaration dispatch](proofs/Declarations.antt) | Every branch requires a run for the modifier list with the exact flags or diagnostic. Demanding member mode on a failed list broke the proof. A successful modifier prefix selects a branch by the next token. Imports, exports, functions, classes and modules require runs with the original mark. Type and enum declarations require their local derivations and the child runs they specify. A variable statement requires a list and a terminator. A missing declaration reports 1146 at the end of the prefix if the token position changed, or 1128 at the original start otherwise. A bare brace after a module or namespace keyword has a separate rule depending on decorator and export flags |
| [Variable declarations](proofs/Declarations.antt) | A private name fails with 18029 unless a lexical issue takes priority. Other targets require a binding derivation. A definite assignment marker can follow a simple name on the same line when the caller permits it. The run retains the binding, the ordinary annotation after the optional marker and the initializer, up to and including any failed child. The same obligations apply to variables in loops and catch clauses. Type and expression bodies still have partial contracts |
| [Declaration lists](specs/Declarations.antt) | Callers prove that the first token can introduce the list. An initial `await` requires `using`. Before the first binding, `of` followed by a contextual identifier and a closing parenthesis omits the list. Otherwise a prefix of advancing comma steps precedes the final declaration or a terminator. Each element requires a variable derivation. A successful list restores the outer `in` flag. Errors distinguish reserved names, invalid starts, child failures and stalled iterations. Direct variable statements select ordinary mode and loop initializers select loop mode. Declaration dispatch also uses ordinary mode after modifiers |
| [Parameters](specs/Signatures.antt) | A `this` parameter cannot take modifiers, a question mark or an initializer. Other parameters parse an optional rest token, binding, optional question mark, annotation and default. Reserved and private names have distinct diagnostics. An equals sign requires an assignment operand. The run keeps the annotation for a receiver. A named parameter retains the binding between the optional rest token and the question mark, followed by its annotation and initializer, including failures. The modifier run survives each of these outcomes. Making it end at the original cursor when modifiers precede `this` broke the rejection proof |
| [Functions](specs/Methods.antt) | The function keyword and optional generator star precede a binding identifier. A name can be absent in an expression or a default export. Other declarations distinguish a reserved word (1359), a private name (18016) and a missing identifier (1003), subject to scanner errors. The method rule checks the corresponding declaration or expression kind and flags. A function expression needs a recursive function run with the flag selected by the async keyword. The run carries the method and its block, including an error in the block. The declaration rule requires the async, default and export flags from the modifier prefix |
| [Type parameter heads](specs/Signatures.antt) | A contextual identifier, `in` or `const` starts a parameter. Each modifier consumes a leaf and advances, or the parser reports a stalled step. The lookahead for `const` requires a modifier target on the same line. A second `static` ends the modifier list. The name uses the enclosing async and generator flags. Invalid starts distinguish 1005 and 1139 subject to scanner errors |
| [Heritage clauses](proofs/Atoms.antt) | Each clause starts with `extends` or `implements`. Both loop invariants retain the expression runs of all preceding bases and any failure. A comma determines whether another element is possible. Invalid followers require 1109 when an element could start and 1005 when a separator was missing, subject to lexical error priority. A clause node includes its last comma. A stalled item or clause requires a failed progress check |
| [Class fields](specs/Methods.antt) | Only a nonoptional field can take a same-line definite assignment marker. The annotation precedes an initializer with the async, generator and no-in flags cleared. A successful initializer restores all three flags. The terminator checks misplaced decorators, calls, missing separators and insertion. Only success appends the property node. The field proof requires recursive annotation and initializer runs, with an assignment run starting just after the equals sign whenever it is present. Spelling suggestions and some keyword-specific diagnostics differ from the compiler |
| [Class member prediction](specs/Prediction.antt) | A finite lookahead skips modifiers until a definite class modifier or a different token appears. The rule tests the next name and its follower, including the line break that permits semicolon insertion. It handles decorators, empty members, generators, computed names, getters and setters. This establishes the lookahead decision |
| [Modules](specs/Statements.antt) | Named modules and namespaces require a contextual first identifier, an IdentifierName at each dot and a final block. A dotted component needs its own module run with a fresh mark and depth check. A string after `module` or a global augmentation allows a block or a semicolon, including insertion. A block requires runs for every nested statement, including a failed last one. Success closes the module block at the opening brace and the declaration at the supplied mark. The declaration rule handles the first module keyword and distinguishes global augmentation |
| [Enums](specs/Declarations.antt) | The enum name needs a contextual identifier. The member list clears the async, generator and no-in flags and restores the incoming flags before the closing brace. Each advancing step requires a property name run, an initializer run, a node starting at the member mark and a comma or list end. An invalid start gives 1132 and a missing separator gives 1357, subject to scanner errors. The derivation retains all earlier runs on failure. The enum branch of declaration dispatch requires this derivation and its child runs |
| [Classes](specs/Classes.antt) | A class requires the keyword, optional binding name, generic parameters, heritage clauses, opening brace, an advancing list of member derivations and closing brace. An `implements` followed by an identifier, private name or keyword starts a clause. Export enables await after the type parameters. Success restores the incoming await flag and closes a declaration or expression at the caller's mark. Failure records the stage and corresponding error. Class expressions with or without decorators retain the generic list, heritage and member runs through the file proof on linked expression paths. Class declarations use the export flag proved for their modifier list. Member runs require the corresponding list in member mode whenever the member parser reaches it. Escaped keywords and module reparsing remain open |
| [Class member dispatch](specs/Classes.antt) | Invalid starts give 1068, subject to scanner errors. Empty members consume a semicolon. Other members need a modifier list and the selected rule for a static block, index signature, accessor, constructor, method or field, or a failure along that path. Static blocks enable await and clear the generator flag. Constructors clear both flags for parameters and bodies. In `class C { "constructor"() {} }` the parser still emits a method where TypeScript emits a constructor. The member run includes the computed name and its bracketed sequence, the field or method run, and the block run for a static block, as applicable. The class prefix retains every run through the next member and both exits |
| [Heritage elements](specs/Atoms.antt) | Every element requires a linked ordinary left-hand side, including on failure. If its root is already ExpressionWithTypeArguments, the entire state is retained. Otherwise a single opening angle requires the type argument derivation and recursive run with the same result. Requiring a successful argument run unconditionally on this path broke the failure proof. Success appends one wrapper over the full base. Failure preserves the exact state and error of the failed child |
| [Heritage lookahead](specs/Prediction.antt) | At the first base and after each comma, an empty object counts as a base only before a comma, opening brace or clause keyword. The rule distinguishes dynamic imports and checks the expression after `implements` to decide whether it starts another clause. Ordinary names respect the surrounding async and generator flags. The terminators are EOF, an opening brace or a clause keyword |
| [Type parameter lists](proofs/Signatures.antt) | With no opening angle the parser leaves its state unchanged. Each parameter requires a head, an optional `extends` constraint, an optional default and a TypeParameter node over the whole parameter. A comma extends the proved prefix only with forward progress. Empty lists, trailing commas and final parameters require a closing angle. All six callers retain the generic list run on success and failure. Constraints and defaults use the conditional mode passed to the list, including defaults parsed after expression constraints. The [type-parameters goal](specs/Links.antt) accumulates runs for each bound, default and expression fallback through the list prefix, including before a later error. Requiring conditional mode for every bound broke three proofs |
| [Constraint expressions](specs/Signatures.antt) | When the argument predictor rejects a type start and the next token can begin an expression, the parser takes a unary operand followed by an optional exponent. The right operand of `**` requires precedence 11. The proof retains the unary and exponent runs, including their failure paths, and the optional default in the resumed parser. Starting the exponent at the operator instead of its right operand broke the proof. The constraint uses a fresh node list, carrying the enclosing cursor, flags and any scanner error. After parsing the optional default, the parser appends the constraint nodes with adjusted subtree indices. A rejected copy requires a forward reference in that list. Proving that this cannot occur still requires stronger tree invariants |
| [Signatures](specs/Signatures.antt) | With no colon, an annotation leaves the state unchanged. A colon requires a recursive run starting immediately after it. An ordinary annotation inherits the caller’s conditional mode. A return annotation requires a predicate or type with conditionals enabled. Method parsing starts type parameters in the incoming context. The parameter list and block use the function's async and generator flags. The method run includes the parameter list and return annotation. Return annotations use the outer flags with await enabled for exported functions. Dropping the export flag broke four proofs. Success restores the incoming flags before finishing. The accessor predictor checks the token after `get` or `set` against the property-name starts and consumes the keyword only for an accessor. An opening brace requires the block grammar. A function expression needs a block. Other methods allow a semicolon, explicit or implicit. A missing body or terminator gives 1005 for function expressions, object members and accessors, or 1144 for ordinary class methods, constructors and function declarations. A scanner error later within the next token cannot hide the earlier missing body. Parts of individual parameters and the caller's choice of flags remain open |
| [Signature modifiers](specs/Prediction.antt) | Each step skips a modifier during function type lookahead and emits its token during type member parsing. Both modes stop when no modifier follows or before a second static. Neither consumes decorators |
| [Type member lookahead](specs/Prediction.antt) | A parenthesis, opening angle or accessor keyword can start a member directly. Otherwise a finite scan skips modifiers and permits a bracket or checks the token after a literal property name. If the modifiers themselves supply the name, the final scanned token is the follower. The rule tests the newline before that follower for semicolon insertion. Invalid starts require 1131 subject to lexical error priority. |
| [Type members](proofs/Signatures.antt) | A leading parenthesis or angle starts a call signature. A leading `new` requires the same lookahead to start a construct signature. Other members scan modifiers first. The index and accessor tests distinguish index signatures, accessors and ordinary keys. A method can have a question mark after the name. Class and type index signatures keep the bracketed parameter run and the optional annotation. Changing the list to use parentheses broke all three index proofs. A property requires an annotation run, initializer run and separator. The proof follows computed keys and initializers into expression parsing and accessor bodies into block parsing. Signature runs include generic bounds and defaults. The member derivation determines the selected alternative and its result |
| [Mapped type prediction](specs/Prediction.antt) | A leading sign selects a mapped type exactly when the next token is readonly. With no sign the parser skips an optional readonly and requires an opening bracket, a contextual identifier and the keyword `in`. The proof uses a single sequence of significant scans. The parameter itself uses IdentifierName so a signed form can contain reserved or private names |
| [Mapped modifiers and parameters](specs/Types.antt) | A sign emits one token and requires the following keyword or question mark without emitting it. An unsigned modifier is optional and emits itself. A mapped parameter requires an IdentifierName, `in` and a constraint type. Its node starts at the name and ends at the end of the constraint. [MappedParameter](specs/Links.antt) retains the full constraint run before the parameter node is appended. Using the state after appending that node broke the proof |
| [Mapped types](proofs/Signatures.antt) | At an opening brace the primary type rule must justify its choice of a type literal or mapped type by the prediction trace. A mapped key can be remapped by `as` followed by a type. The closing bracket, optionality, value annotation and semicolon step precede the remaining member list. The proof carries the recursive obligations for that list into the result. Both forms require the correct enclosing node on success. Successful and failed constraint, remapping and annotation calls retain their recursive runs. Earlier runs survive later errors, including the closing bracket and separator checks |
| [Type bodies](specs/Methods.antt) | An opening brace starts a finite list of type members. Only EOF and a closing brace end the list, and a closing brace is required there. The proof carries the recursive obligations for each member through the loop, a member failure, the progress guard and the final expectation. A nonadvancing successful member gives 1128 subject to lexical error priority |
| [Type signatures](specs/Methods.antt) | Call, construct, method and accessor signatures parse type parameters in the enclosing context. Parameter defaults and accessor blocks clear the async and generator flags. The signature run includes the parameter list even on a stray arrow. The return annotation starts in the restored enclosing context. Starting it before restoration broke four proofs, including block failure. A stray arrow before a return annotation gives 1005 for calls, constructors and methods even after a newline. An accessor block requires a recursive block derivation through failure or success. All other endings require a member separator or semicolon insertion. Methods and type signatures retain their generic list run before changing the async or generator flags. Using the altered context for the end of the generic list broke eight proofs. Decorator expressions and signatures have separate recursive agreement steps |
| [Types](specs/Types.antt) | Successful type expressions, operands, tuple items, references, mapped types and signature members produce roots in the specified categories with their input marks. Entry to `parse_type` clears the async and generator flags for the child and restores them on both outcomes. The nonconditional mode excludes conditional roots. The proofs also cover absent annotations and type parameters and invalid type members starting with a colon or question mark |
| [File](specs/File.antt) | Every raw result has an initial state, a finite sequence of advancing statement transitions, an EOF or error exit, and a report that prioritizes pending lexical errors. Every checked result arises from such a raw result and the structural check. Both successful and failing statements require a recursive run in file mode. The same relation in nested mode covers statements in blocks, switch clauses, module bodies and required statement positions. The expression branch at file level and in nested blocks additionally requires a linked sequence and all its assignment proofs, including arrows whose bodies return to statement parsing. For variable heads the statement must exhibit a `const enum` lookahead, a negative variable prediction or a positive prediction followed by a list in ordinary mode. On success it must also consume a semicolon or permit insertion and append the statement node. Failure must arise from the list or the terminator. A declaration branch now requires its dispatch derivation. [FileAgreement](specs/FileAgreement.antt) compares the whole result, including the first diagnostic and its offset, at each fixed budget |
| [Greater](specs/Greater.antt) and [Operators](specs/Operators.antt) | Longest right-angle operator and bounds, precedence, right operand threshold and restrictions on continuing with `in`, `as` or `satisfies` |
| [Parser contracts](src/parser.rt) | Checkpoint state and truncation, leaf and parent construction, EOF lookahead, retaining a pending lexical error on consumption, expectations, semicolon insertion and the depth-entry guard |
| [Subtree copies](specs/Tree.antt) | Appending a separately built tree preserves every prior node. Each copied node retains its kind and span, with its first index increased by the original destination length. A forward reference stops the copy at the first such node, with the preceding nodes copied according to the same rule |
| [Tree](specs/Tree.antt) | Raw parser success gives the final EOF and source-file construction. The total checker decides File, which constrains all node ranges, subtree indices, the final root and EOF positions, and local binary operand and operator layout. Every successful checked parse satisfies both properties |

Five deliberately broken builds failed proof checking in isolated workspaces.
Advancing two bytes in the ASCII name loop broke its invariant. Giving addition
multiplicative precedence broke the rank contract. Accepting any nonempty tree
in place of `check` broke `parse_checked`. Emitting a block at the root broke
`file`'s return contract. Giving `parse_type` the same rank as `type_expression`
failed the decrease obligation for that call. In a separate focused check,
replacing `next_min(op, rank)` with `rank` in the right operand call failed
the infix derivation at `binary.pair`. That change would make operators such
as subtraction associate to the right. Reversing the multiline-comment line-break test also
failed the preservation proof for the skipped trivia trace. Omitting `==`
from the adjacent equals test failed the instantiation prediction proof at
the return that accepts a binary operator. Changing the type argument
separator to a semicolon broke the proofs for loop preservation, progress
failure and the final argument. Extending speculative type argument parsing
to `<=` broke the opening token premise on both outcomes. Removing `?`
from the decisive tokens after a parameter broke the tail prediction proof.
Emitting a function type instead of a constructor type failed the dispatch
proof even though both are valid type node kinds. Using the method's own
async flag in its return annotation broke the header proof for both successful
and failing methods. Removing comma from the tokens allowed after a
question mark in index lookahead broke the prediction proof. Replacing
the required colon in an object binding alias with a comma broke three
obligations in the recursive binding derivation. When a closing brace
replaced a closing parenthesis in the contextual `of` lookahead, the
proof tactic reached its case split limit on the positive prediction.
Passing loop mode for an ordinary variable statement broke the recursive
proofs for a failed list, missing terminator and successful statement.
Allowing `in` in the loop initializer broke two proofs. Starting the else
body before consuming `else` broke both body outcomes. Using the switch start for a statement
inside a clause broke the inner loop invariant. Changing the specification to allow rollback only on
2321 broke the proof at each of the three speculative probes.
Restoring scanner priority at the depth limit broke the failure proof for
`enter`.
Reversing the sequence states for return and throw broke four proofs.
Enabling definite assignment in the catch variable obligation broke
three. Substituting nested mode for file mode broke the statement
failure proof in the file loop.
Routing `import.meta` to an import declaration broke both the successful
statement proof and the proof for failed imports. Disallowing `in` in the
middle operand of a conditional broke four assignment proofs, including
the proof that propagates a failure in that operand. Reversing the input
and output states in the first sequence child obligation broke just the
corresponding assignment link in the loop initialization proof.
Requiring an arrow block to disable `in` in the linked proof broke both
the successful arrow proof and the one for a failed block.
Clearing the pending scanner error on entry to `parse_left` broke its
frame proof. Appending a duplicate literal node with the same kind and
range broke the exact emission proof for primary expressions.
Changing the parent of a property access to an element access caused the
last state equality in the property proof to reach the case split limit.
Requiring heritage mode for an ordinary left-hand side broke four
proofs, for success and failure of both unary expressions and decorators.
Starting an array hole at the next comma instead of the previous token
end broke the omitted node proof. Looking two tokens ahead after `get` or
`set` instead of one failed the accessor prediction proof. Forgetting
an earlier `async` when consuming a later modifier broke the loop invariant.
Swapping the async and generator flags for ordinary object methods failed
the property proof for both a successful and a failed method call.
Reversing the states of the property requested by an object list failed
the proof for both a successful property and a rejected one. Asking for a
sequence run with `in` disabled inside a group broke the closing proof.
Disabling constructor mode after `new` broke both primary proofs for that
branch. Reversing the states of a rejected binary right operand broke
the proof for failed precedence recursion. Raising the minimum precedence
from 1 to 2 for a plain operand failed its assignment proof. Reporting
1003 instead of 1359 for a reserved declaration name failed the required
name proof. Requiring both an outer await context and an export to
enable await in the return annotation broke four method proofs.
Replacing 1139 with 1005 for an invalid start of a type parameter broke
the proof for that branch. Using a Parameter node in place of TypeParameter
broke the proofs for a final parameter, a comma and a stalled step.
Assigning every copied node the same first index broke the copy invariant.
Changing the precedence of the exponent in a constraint from 11 to 10
broke both the successful and the failing expression proofs.
Reporting a missing decorated class at the next token start instead of
the previous token end broke both diagnostic proofs. Parsing the operand
of a decorator as an ordinary chain broke its success and failure proofs.
Clearing that flag only after `new` broke both constructor branches.
Changing the brace that permits an empty object before a class body
broke the heritage lookahead proof. Forcing type arguments during the
initial expression parse broke all four heritage element proofs.
Consuming a semicolon between bases broke preservation of the list
invariant and the stalled-step proof. Substituting `class` for `get` in
the member name exception broke two branches of the lookahead proof.
Stopping the class modifier list at `static }` in place of `static {`
broke both the stop and continuation proofs. Disallowing `in` inside
a field initializer broke three proofs, covering a failed initializer,
a failed terminator and a completed field. Disabling await in static
blocks broke the dispatch proofs for both a failed and a completed block.
Requiring both an enclosing await context and an export to enable await
broke the class proofs for a failed heritage clause, a missing opening
brace and initialization of the member loop. Swapping the async and
generator flags in the specification of recursive block calls broke
both the successful and failed method body proofs. Requiring the
initializer expression to start on the equals token broke the proofs
for a rejected expression and a successful initializer. Reversing the
member input and output in the recursive call specification broke
loop preservation and the member error and progress error proofs.
Starting an enum member at the declaration mark broke preservation and
the two error proofs that require a completed member. Emitting the
original token kind for a meta-property name broke its transition proof.
Emitting an ordinary block instead of a module block broke the proof
for a completed module. Checking the line break before the name
instead of the one after it broke the type member lookahead proof.
Inheriting the enclosing generator flag for signature parameters
and accessor blocks broke six proofs. Skipping a modifier in emission
mode broke the signature modifier loop invariant. Choosing a call
signature for a construct signature failed on kind 180 versus 181.
Expecting a closing bracket after the member list broke its final step.
Allowing reserved words in the unsigned mapped lookahead broke its proof.
Expecting `as` in place of `in` in a mapped parameter broke three proofs.
Using `in` to introduce key remapping broke the key derivation and the
remapping error proof. Reversing the dot test for `intrinsic` broke both
branches of the alias value proof. Permitting reserved words after
`type` or `interface` broke the declaration prediction proof. Consuming
the next token after a standalone `declare` broke its expression proof.
Ending declaration prediction immediately at `static` broke the proof of
the modifier step. Reporting 1003 instead of 1142 after a line break
in an alias head broke the diagnostic equality in the declaration proof.
Replacing the attribute separator with a semicolon stopped both the
loop preservation and stalled progress proofs at the tactic’s case limit.
Changing the private suffix error offset from its own end to the end of
the preceding dot broke the proof of the right side of a qualified name.
Allowing a shift token to start type arguments in a plain query broke
the reference proof on both successful and failing argument lists.
Retagging a nullable tuple element as rest instead of optional passed
the root category check but failed the exact node update proof.
Changing the tuple separator to a semicolon broke three list proofs.
Clearing a pending error after the question-mark lookahead broke its
state restoration proof. Reversing the conditional mode in the
`infer` constraint test broke both the commit and rollback proofs.
Wrapping an exclamation suffix in a nullable node broke the proof of
the operand loop step even though both node kinds have valid type spans.
Forcing conditional types on for every parameter annotation broke five
proofs for ordinary and `this` parameters.
Resetting the mode for defaults after an expression constraint broke
the three proofs for errors and success after parsing the default.
Forcing that mode on in the call to the generic list from a function
or constructor type broke both the list failure and success proofs.
Requiring the signature to end at its initial position broke the
arrow attempt proof. Replacing the discarded trial with a successful
zero-width signature broke the rollback proof.
Removing the slash exception after `extends` broke the TSX prediction proof.
Using the next token start for 1385 through 1388 broke both proofs of
the diagnostic offset.
Using a bar for the leading and repeated intersection separators broke
the prefix, progress error and final element proofs.
Allowing another conditional at the top level of the bound broke six
recursive proofs, covering a failed bound through the successful node.
Omitting byte 128 from the backward scan broke the proof of the previous
character position.
Reversing the newline test before `this is` broke the plain receiver
proof and both predicate outcomes.
Changing the inner node of a negative literal type to PostfixUnaryExpression
left the outer type intact and broke the inner constructor proof.
Ending the star at its start instead of the next byte broke the rescan
proof even though the node kind was unchanged.
Reporting a space in a namepath at the following token broke the proof
of the diagnostic offset.
Requiring a closing bracket in place of the JSDoc function's closing
parenthesis broke both annotation outcomes and the missing delimiter proof.
Changing 1110 to 1003 for unmatched base type starts failed the rejection
proof. A premature return after a postfix exclamation mark broke the
operand derivation and five new suffix comparisons.
Pointing Unicode overflow at the end of the run instead of the first hex
digit broke the escape diagnostic proof.
Emitting a template head in place of a middle broke the proof at the
substitution opener. Switching off tagged mode for a simple template
literal type broke its leaf proof. Ending a template literal type at a
middle segment instead of a tail failed three obligations.
Disabling `in` during substitution failed the child run proof.
Calling the template parser in ordinary mode after a tag failed the
caller proofs for both outcomes. Reversing the adjacency test in JSX
strings failed four proofs. Accepting a child spread in an attribute
value broke the opening brace proof. Raising the UTF-8 scalar ceiling
to U+11FFFF failed the decoder proof. Moving the first identifier
start interval down one code point preserved order but failed the
table proof. Requiring a start character in a continuation position
failed the suffix proof. Ignoring an opening regex bracket broke
preservation of the pattern invariant. Replacing an identifier with a
`this` node failed the name proof. Replacing 1199 with 1126 or 17021
with 1127 broke the corresponding escape proofs. Replacing a JSX
namespace node with a property access failed the tag-name proof.
Selecting the syntax error on tied offsets broke the JSX priority
proof. Replacing a named attribute with a spread failed the list proof.
Using U+00A0 for the leading next-line exception failed the whitespace
proof. Omitting carriage return or interchanging 1381 and 1382 broke
the JSX text proofs. Resetting to the start of unterminated regex or
JSX text failed the respective end-position obligations. Comparing
each identifier with itself broke the tag comparison invariant.
Consuming only the first byte of `</` broke the closing-name proof.
Using a fragment diagnostic for an erroneous generic element or an
opening node for its closing tag failed the respective JSX proofs.
Reversing the second `as` test, checking export names as import bindings
or replacing the comma with a semicolon broke specifier proofs.
Substituting an assignment for the source sequence broke both the grammar
and recursive run obligations. Inverting the line test broke the attribute
proof. Permitting reserved words after an alias equals sign or namespace
import, allowing a comma in the `type from` lookahead, and reversing
the deferred alias guard also failed. Appending a namespace import for
an export and disabling the export await context failed their proofs.
Using `default` to record the export flag exhausted the modifier proof's
case split limit. Swapping the export and default flags passed to a
function broke its declaration proof. Reversing the declaration's
input and output states in statement selection broke the success proof
and the three declaration error branches.

### Known differences

The tokenizer agrees with the byte-level specification of token kinds,
ranges and diagnostics. The public tokens omit cooked literal values.
[Scanner comparisons](oracle.mjs) cover kinds and spans. The scanner
callback stream differs from the single diagnostic stored on a token.
For `-01`, TypeScript's scanner reports 1121 at position 0. The number
token here stores offset 1 and the parser accounts for the minus sign.
For `08e-`, the compiler scanner reports 1124 at 4 and then 1489 at 0.
The Rattle token retains 1489 at 0.
The operational grammar still differs from TypeScript on some accepted
and rejected files. For example, in `type T = infer U\nextends A. ? X : Y;` with
a newline before `extends`, TypeScript rolls back after recovering from
the missing name and reports 1128 at byte 17. This parser stops at
1003 at byte 28.

A node stores the start of its first token. For a JSDoc type TypeScript
reports the first comment before it instead, so in `type T = /*c*/ *;`
the star node starts at byte 9. [compiler_start](src/origin.rt) computes
that position from the source and the finished tree. It scans from the end
of the previous node and keeps the first comment after the last ordinary
token. Inside a JSDoc function type a skipped star also starts every type
except a name. [Origin](specs/Origin.antt) defines the scan and proves that
it has one answer, never after the stored start. The tree printer uses this
function. The nodes returned by `parse` and their nesting proofs are
unchanged. At `34ddce7dd` the three `tuple-trivia` cases differed. The
verified binary with this change (tree SHA-256 `e8ebd842e500…`) matches them
and 56 further cases in `doc-starts`, 48 of which failed before. Accepting a
token that ends at the start as a crossing, dropping comments after a skipped
star, keeping the end of a comment instead of its start, scanning from the
start of the previous node and excluding the namepath kind each failed the trial.

At `d76267a98` all 52 raw scans in the three additional recovery groups
below matched. The remaining 17 differences were 15 first diagnostics
and two accepted trees.

The `angle-recovery` group covers missing arguments in an expression's type
argument list, such as `f<,>();`. The binary at `34ddce7dd` matched 50 of
its 74 cases. TypeScript records 1110 at the comma, keeps reading the list
and commits to it if the next token allows a type argument list. For
`f<,>.x;` it then reports 1477 at byte 1 and for `super<,>();` 2754 at
byte 5. The parser rereads the list from the comma and keeps the first error.
The verified binary with this change (tree SHA-256 `9d49f93aa5c1…`)
matches all 74. The group now runs in the main suite with 20 further cases
and 22 additional TS and TSX probes covering repeated omissions, adjacent
equals signs and the lookahead after `import`.

[InstantiationGrammar](specs/InstantiationGrammar.antt) distinguishes
an absent probe, a failed list, a rejected follower, a clean acceptance,
a recovered list and depth exhaustion. The first three restore the
entire entry state. [InstantiationCorrespondence](specs/InstantiationCorrespondence.antt)
preserves every attempted list in both directions. The retry uses the
token scanned at the diagnostic offset in the original state.

The `outcome` theorem identifies the child that produced an error.
TS2321 belongs to the failing list at the returned state. For a recovered
list, the first attempt after the opening rescan supplied TS1110, and a
later successful list supplied the returned state. This precedes any
diagnostic changes made by the caller. Dropping failed attempts or
keeping the last error broke both translations. Requiring a recovered
list to end at the entry state broke the outcome proof.

All five exits of [`type_args`](src/parser/expression.rt) require
[Instantiation](specs/PhraseResult.antt). The result includes grammar
trees for the children identified by `outcome`. At limit 256 the
grammar derives a state and result if and only if the parser returns
them. Ordinary answers persist at larger limits. A valid, fresh cursor
with the phase-zero budget excludes exhaustion. Forcing the heritage
flag to false broke all five proofs.

[Restart](specs/Restart.antt) states when the list may resume. Error 1110
must point to a comma after the previous start. One level inside the list,
the retry consumes just the comma. Deeper inside, the token before the
gap must end with an opening angle or a comma. The parser scans again
from just after the outer opening angle or the previous retry comma.

[AngleScan.Match](specs/AngleScan.antt) relates the scan to a sequence of
names, dots, commas and balanced angle tokens. At the specified byte the
scanner must find a comma inside a nested list. The scan stops on the
closing angle that empties the stack after that comma. After the gap,
parentheses, brackets and braces normally push their own closing
tokens. Each explicit close must match the top of the stack. A closing parenthesis may also
consume the following arrow. The scan recognizes group boundaries and
can cross type members, literal types, unions and intersections inside
them. A rest marker can occur within a bracket or parenthesis pair.
This recovery path does not construct a type tree.

Immediately after the omitted argument, [TypeGap.Missing](specs/TypeGap.antt)
also permits an inferred close before a real `>`. Its alternatives cover
an empty tuple or object, a single atom in a tuple or parentheses, a rest
or optional tuple element, and a single typed name with an optional question
mark. An atom here is a name, a literal or one of the listed keywords.
The next scan still has to consume the angle. A bare `(`, an untyped
property or a mismatched closer does not select this recovery. The rule
does not handle an unclosed group containing multiple members or a
compound type. The `edge-exact` theorem proves the inferred boundary
in both directions. Skipping the empty-body case failed the AnTT check.

The AnTT proof gives both directions for every proposed positive end offset.
Every transition consumes at least one byte, so a token budget equal to
the byte length suffices. The grammar for the scan has no budget.

The retry token starts at the comma and ends after the matched close.
The next token must close the outer list or separate its arguments.
A separating comma permits another retry at that later byte. The outer
parser still consumes its own close and applies the ordinary follower
test. The loop measure uses the strictly increasing start. The cursor
proof bounds the extended end by the source length.

For `f<,A<,>,,B>();` the first error is TS1110 at byte 2. At `b496bf559`
the comma after the nested list prevented recovery and the parser
reported TS1109 at that byte. With a property access instead of a call,
the enclosing rule can now give TS1477 at the opening angle. The
`angle-nested-next` group covers 540 TS and TSX cases with earlier,
nested and later omissions, including rollback with a missing outer
close, a plus or an adjacent equality operator. The previous binary
matched 306. The updated binary matched all 540. Restoring the previous
test in `nested_close` broke its AnTT proof.

For `f<A<,>>();` this gives 1110 at byte 4. With `+ x` after the angles the
parser rolls back and reports 1109. The `angle-nested` group exercises 74
TS and TSX cases including member access, constructors and an earlier
omission. The `angle-nested-open` group covers 60 cases, including the
eight earlier differences with omitted, preceding and following arguments
and deeper nesting. The `angle-nested-structured` group adds 174 calls,
property accesses and rollback probes with structured types and mismatched
delimiters. The `angle-nested-unclosed` group includes the eight former
differences with missing brackets and braces. Its 198 comparisons also
test the diagnostic at the preceding angle for a following property access,
rollback on a following plus, and the distinction between empty brackets
and an empty parenthesis without a close. All five nested groups run in
the main suite.

[TypeArguments.Trail](specs/TypeArguments.antt) records the restarts and
their calls. [ProbeProof](specs/ProbeProof.antt) proves that two runs give
the same parser and answer. [ProbeDriver](specs/ProbeDriver.antt) constructs
an answer at every ready state. Dropping the first error, reporting 1005 in
place of 1477, sending every error of a `super` probe to the caller
or allowing a restart at the same byte each failed the trial.

Run `node oracle.mjs tree contexts ../bazel-bin/typescript/tree`
to compare six additional cases. At `d76267a98` all six raw scans and
all six trees or first diagnostics matched. This includes the await
expression in `await(p); export {};`.

Run `node oracle.mjs tree await-recovery ../bazel-bin/typescript/tree`
for four additional cases outside the table. At `d76267a98` all four raw
scans matched. Two first diagnostics matched and two trees differed.
For `await {}; export {};`, TypeScript returns the export twice with the
same byte range 10..20. This parser emits one export. Duplicating the
statement would violate the statement order theorem. For
`await!x; import await from "m";`, TypeScript reports 1005 at byte 27.
The build at `4903e180` accepted the import in both TS and TSX.
The build at `d76267a98` reports 1005 at byte 27 in both.
[AwaitBoundary](specs/AwaitBoundary.antt) now identifies an interior
script boundary in a marked probe statement with a single identifier or
simple literal after `await` and `!`, `++`, `--` or `~`. For `await!x;`
the first parse can stop at byte 6, after the postfix assertion.
The probe sees a single statement ending at byte 8. Retaining byte 6
keeps await context active for the following import. A newline before
the operator or a tilde puts the boundary after `await` instead.
In the 104 cases of `node oracle.mjs tree await-boundary`, the Spark
comparison went from 62 matches to 104. The group now runs in the main
suite. Compound operands such as `await!x.y` remain outside this rule,
as does the duplicated export above.

Nested ambiguous conditionals can reparse the same suffix repeatedly.
The termination proof gives no polynomial time bound.

After a tagged template that starts a statement, TypeScript can recover to a
missing semicolon and report 1443 at the opening backtick. On the bytes of
<code>tag&#96;${T @</code> it does so at byte 3. The build at `d76267a98`
stopped at 1005 at byte 8 and matched 10 of the 18 cases in
`template-recovery`. [TagError](specs/TagError.antt) defines the replacement
for expression statements and `throw`. It looks for a completed tagged
template that covers the statement, or for an open template with a single
operand before it. Depth exhaustion keeps its code in both directions.
In `throw x y;` the parser now reports 1434 at the name. `throw declare y;`
is accepted as in TypeScript. The builds before this change rejected it.
The first 182 cases cover these recovery paths. Twenty more cases compare
open and closed fragments, tagged and ordinary escape errors, a missing
brace after spaces and an unfinished comment in TS and TSX. For the three
bytes <code>&#96;\8</code> the
[Lean rule](../../lean/Spec/TypeScript/Full/TemplateExamples.lean)
reports an unterminated template at byte 3. TypeScript 5.9.3 and 6.0.3
also list TS1160 first in `parseDiagnostics`. Their file-level
`getSyntacticDiagnostics` lists TS1488 at byte 1 first, as does Rattle.
For <code>&#96;${x}\8</code> all three agree on the escape at byte 5.

For malformed JSX, TypeScript often reports 17008 at a tag it could not
close, before the error inside it. The build at `d76267a98` matched 23 of the
30 cases in `jsx-recovery`. Three rules in
[JsxOpeningError](specs/JsxOpeningError.antt) and
[ClosingTag](specs/ClosingTag.antt) now cover more of them. When a direct
child consumes the parent's closing name, [JsxParent](specs/JsxParent.antt)
reports TS17008 at the child. In `<A><B></A>` this is byte 4. The comparison
checks the entire spelling and shape, including dots and namespaces.
An incomplete `</A.>` cannot match. Otherwise, an ordinary child error
yields TS17008 (TS17014 in a fragment) when no `</` occurs at or after it.
In attributes, recovery that resumes at a `</` or at an angle with a later
`</` gives 17008, and a second element there gives 2657 at the first one.
A `</` directly after a tag name or an attribute's equals sign no longer
starts type arguments or an element. The group has 52 cases with these.

The `jsx-parent` group in [oracle.mjs](oracle.mjs) compares 65 TSX cases.
Against TypeScript 5.9.3 and 6.0.3 the parent rule improved tree and first
diagnostic matches from 29 to 65, with all 65 token lists matching.
The separate `jsx-outer-recovery` group records eight remaining differences
in first diagnostics. These include another unclosed ancestor in
`<X><A><B></A>` and the adjacent root in `<A><B></A><Z/>`.

Both groups now run in the main suite. The verified binary with these
changes (tree SHA-256 `789999e95c0b…`) matched 22,036 of 22,036 fixtures,
706 of 706 corpus inputs and 330 of 330 deletions, for tokens and trees.
Twelve mutations of the new code were rejected. Recovery elsewhere is still partial.
In `const x = <A><B>{a b}</B>;` TypeScript reports 17008 at byte 11. This
parser reports 1005 at byte 19, because a closing tag follows the error.
In a local fuzz run of 3,501 mostly malformed nested JSX inputs the unverified
smoke build matched 1,931 answers, up from 1,572 before the child rule.
In TSX, `A<//c` followed by a newline is accepted here and rejected by
TypeScript, which reads `</` as one token. An unterminated comment directly
after `${` gets 1010 here and 1109 at the end of the brace there.

For the TSX input `const x = <A>\n=======\nx</A>` with actual newlines,
the compiler accepts the file and reports a JSX text start of 27 and
end of 23. The structural check excludes inverted spans.

For generic tags run
`node oracle.mjs tree jsx-generic-recovery ../bazel-bin/typescript/tree`.
The verified build at `acee380c` matched 216 of 224 first diagnostics.
For example, in `const x = <A<T></A>;` the compiler recovers after the missing
`>` of the opening tag and reports 17008 at byte 11. That build stopped at
1003 at byte 15. At `de9a68177` all 224 passed the Spark smoke comparison.
At `d76267a98` the verified binary matched all 224 in the main suite.
[JsxOpeningError](specs/JsxOpeningError.antt)
specifies the limited diagnostic change. The attribute error must be 1003
at `</`. After the slash, a `>` must occur before another slash and
no further `<` may occur. The decision preserves
depth exhaustion in both directions. Using the error cursor instead of the
tag name for 17008 failed verification. This test on the remaining bytes
does not reconstruct a recovered attribute list.

Nested ambiguous parentheses take time that doubles with each level,
because a failed arrow attempt is parsed again as an expression. The
shapes are nested `(b = (b = x))`, the same inside either branch of a
conditional, and nested `a ? (x) : y => (...)`, where the arrow body is
rolled back. On a local build without proofs, 24 levels of the first
three exceeded 2 s and 20 levels of the last took 2.3 s. The results are
still correct. TypeScript avoids the repeated work by remembering failed
positions. Doing so here needs a proof that a failed attempt fails again
after the earlier nodes and the depth change.

The proof covers the implemented grammar. Correspondence with the full
TypeScript language remains open, including contextual rescans, error recovery
and the interpretation of node relationships. Structural checks alone permit
trees that could never arise from the source. Rattle's compiler verdicts apply within its
[trust and resource assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md),
including possible stack exhaustion. The annotation inventory and the compiler
verdicts cannot substitute for these missing specifications.

### Grammar obligations

[compiler-rules.tsv](compiler-rules.tsv) starts from the pinned compiler
and points to the local contracts. [compiler.mjs](compiler.mjs) parses
the compiler's own parser closure and follows references resolved by its
type checker, including callbacks passed to list parsers. It finds 245
functions in the four parsing name families reachable from
`parseSourceFileWorker`. The [report](CONTRACTS.md#typescript-compiler-inventory)
separates mappings, known limitations, shared helpers and missing rules.
Static references include speculative and recovery paths. The count excludes
unnamed subrules and helpers with other names. It measures neither language
coverage nor proof completion.

The [production evidence report](CONTRACTS.md#production-evidence) also
follows helpers outside the four name families. It counts a local link
when the compiler extraction succeeds and [CompilerEvidence](specs/CompilerEvidence.antt)
checks the equivalence between a recursive run and the corresponding
grammar, plus the implication from the exact implementation contract.
The report gives one shortest path to missing evidence, following direct
and indirect references through recursion. For example, removing the
annotation entry from an otherwise complete test set leaves a gap at
`parseVariableDeclarationList` through its `parseVariableDeclaration`
callback. This is a conservative inventory. It includes shared helpers
and paths the syntax parser never takes. The compiler extraction and the
translation of its tests into AnTT still need human review.

The generator also reads the 41 token labels in the compiler's
`parseStatement` switch. [KindAgreement](specs/KindAgreement.antt)
proves both directions of the token classification, including the two
recovery labels. For 14 direct cases it checks the successful root kinds
against [the generated relation](specs/CompilerKinds.antt). This relation
uses the parser call names, the two numeric jump arguments and the three
alternatives for a `for` statement. The actual `parse_statement` has
a postcondition for those cases. Changing the expected root for
`continue` from 252 to 253 broke `KindAgreement.direct`.

[CompilerStatements](specs/CompilerStatements.antt) also retains the
actual calls and the 21 guarded cases. Three guards test `let`, `using`
or `await using`. Eighteen ask whether a declaration starts here. When
a guard fails the compiler falls through to an expression or labeled
statement. The extractor checks the guard, the selected call, the
`break` and the fallback. The generated predicates group calls that
share a production in the Rattle grammar.

[CompilerLookahead](specs/CompilerLookahead.antt) records the 25 labels
and default of `isDeclaration2`, the modifier and export lookaheads,
and the conditions for names and bindings. The extractor checks the
helper bodies it translates. [VariableLookahead](specs/VariableLookahead.antt)
specifies the variable test directly from significant tokens, including
the extra token after `of` in a plain `for` header. The `starts_variables`
postcondition proves both directions. Replacing the colon after `of`
with a different token broke the binding proof.
[DeclarationLookahead](specs/DeclarationLookahead.antt) requires a finite
path of continuations ending at the first decision. It proves that
`starts_declaration` returns a given Boolean exactly when that path
yields the same Boolean. Changing the token skipped after `export` from
`type` (156) to 155 broke the proof of the second lookahead.

[CompilerTokens](specs/CompilerTokens.antt) holds 39 more token tests.
The extractor runs each compiler helper symbolically over the next few
tokens, their line breaks and the context flags. It follows `nextToken`,
`lookAhead`, switches and calls to other helpers and refuses loops or
any test it does not recognize. [TokenEvidence](specs/TokenEvidence.antt)
compares each with the contracts of the functions that make the same
decision here. For example, `modifier` accepts a keyword exactly when
`nextTokenCanFollowModifier` does. Some results carry a side condition.
The [`follows_instantiation` contract](src/parser/expression.rt)
combines `canFollowTypeArgumentsInExpression` with the compiler's
earlier rejection of a longer operator. An adjacent `=`, `==`, `===`
or `=>` after the closing angle prevents an instantiation. With trivia
in between, the compiler's follower predicate alone decides. For
same-line `import` the decision also depends on the next token.
[ProbeDriver.choice](specs/ProbeDriver.antt) obtains the token domain
from the closing angle of every successful list and proves both
directions of this test. Heritage accepts a completed list without
testing its follower. Moving the adjacency test by one byte or fixing
the helper's result to false broke verification.

`nextTokenIsIdentifierOrKeywordOrLiteralOnSameLine` agrees outside an
await reparse. The [report](CONTRACTS.md#terminal-helper-proofs)
gives each scope. Seven changes to the extracted tests each failed the
trial, including dropping the line break after a modifier.

[SiteEvidence](specs/SiteEvidence.antt) covers node positions and three
context readers. `FullStart p i` says that byte `i` is at or before the
current token and that scanning from `i` reads a token starting at the
same byte. Several offsets in the leading trivia can satisfy it.
`getNodePos` proves it for `p.end`, the offset that plays the role of the
compiler's `getTokenFullStart`. `mark` records the first significant byte
instead, so a node's start here differs from the compiler's `pos` when
trivia comes first. `finishNode` shows that `finish` adds one node with its
kind and children and ends it at `p.end`. Both results assume a valid cursor,
which does not hold right after a template token is rescanned.
The other three describe how the yield, await and `in` flags affect names
and the start of an argument. The context setters are not covered.

[StatementStart](specs/StatementStart.antt) specifies the source test
for a misplaced statement. After `import`, it accepts both declaration
followers and the expression starters `(`, `.` and `<`. An `export`
requires a declaration. For restricted modifiers such as `public`, the
declaration test applies when a word follows on the same line.
[StartAgreement](specs/StartAgreement.antt) proves both directions
against the lookahead traces. All four returns of
[misplaced](src/parser/statement.rt) prove the exact Boolean verdict.
The grammars for required statement bodies and switch clauses use
this source test directly. Neither the case list nor the switch
production needs a depth budget to decide which tokens start a statement.

[StatementRoute](specs/StatementRoute.antt) chooses a child production
from the current token and source lookahead. For example, `const enum`
selects a declaration while an ordinary `const` selects bindings.
An expression is the fallback after excluding fixed statements,
static imports, declarations and variable starts.
[RouteAgreement.select](specs/RouteAgreement.antt) gives exactly one
child for any accepted start other than the empty statement. The
uniqueness proof applies even without the acceptance assumption.
Blocks have their own entry path. For each of the other nine targets
the source rule agrees in both directions with the dispatcher's guard
on an accepted start.

[StatementProduction](specs/StatementProduction.antt) describes the
whole statement step. Exhaustion leaves the input state unchanged.
A misplaced start records the entered depth and selects a diagnostic
from the token and the file context. A semicolon emits an empty
statement directly. Every other accepted start requires a single
child derivation. A successful child returns to its parent's depth,
while a failure retains the child's state.
[EntryAgreement](specs/EntryAgreement.antt) extracts each production
and its child obligation from a local step and reconstructs a run
given the production and the required child run.

[ValueLaw](specs/ValueLaw.antt) states uniqueness and stability for a
parser state paired with a result of any success type. Two successful
runs must agree on the returned value as well as the final cursor and
tree. Two failed runs must agree on the diagnostic and final state.

[ValueResult](specs/ValueResult.antt) lifts uniqueness, depth replay and
sufficient-depth proofs to a grammar tree. Its `Checked` theorem requires
a proof that ordinary runs are exactly those without depth exhaustion.
The premise for ruling out exhaustion depends on the rule.
[PhraseResult](specs/PhraseResult.antt) specializes the theorem to
parsers that return the unit value on success.

[StatementResult.Checked](specs/StatementResult.antt) is a postcondition
on all sixteen returns of [parse_statement](src/parser/statement.rt).
A proposed state and result equal the actual pair if and only if a
grammar tree derives them at the same depth limit. Every result except
depth exhaustion persists at all larger limits and agrees with every
non-exhausted derivation at any limit. A valid, fresh cursor with
`DepthRoom.Ready cap 7` guarantees a non-exhausted derivation.
The executable uses `cap = 256`. Given a valid cursor and a well-formed
input forest, success also provides the tree's encoding and its
[statement layout](specs/StatementDispatch.antt).

[StatementLookahead](specs/StatementLookahead.antt) connects these tests
to the child production in every statement run. The same verdict is a
postcondition of `parse_statement`, including returns on child errors.
A static import uses the declaration guard and an import child. A
non-enum `const` takes the declaration guard and the variable child.
For `catch` and `finally` outside a handler, Rattle reports a misplaced
token before dispatch. The theorem separates that early exit and the
depth limit from calls that follow the compiler’s choice. It does not
assert equivalent recovery or prove the compiler’s implementation of
the selected child.

[InvalidNameAgreement](specs/InvalidNameAgreement.antt) covers the four
declaration heads handled by `parseErrorForInvalidName`. The extractor
checks each call in the compiler and records its missing-name token and
two diagnostic codes. On the unterminated identifier branch of
`expression_statement`, the reported error agrees in both directions
with that table and the scanner priority rule. A scanner error wins a
tie, and an unterminated block comment keeps its own diagnostic. Changing
the generated code 2457 to 2456 broke both directions. The enclosing
missing-semicolon recovery remains partial. Run `node oracle.mjs tree
name-diagnostics ../bazel-bin/typescript/tree` for the 58 TS and TSX cases.

[InferAgreement](specs/InferAgreement.antt) proves both directions of
the `infer_bound` decision. The extractor reads the `extends` and `?`
tokens and checks the conditional-type context, the speculative call
and its rollback. A successful child is retained if conditional types
are disabled or the next token differs from `?`. Otherwise the entire
parser state reverts to its value before `extends`. Changing `?` to
`:` broke both directions. [TypeAgreement](specs/TypeAgreement.antt)
requires a childless identifier followed by the optional constraint
within node 169. The result is retained in the shape of the containing
`infer` operand. Requiring a type in the identifier slot broke this
proof. A child failure propagates here. The compiler can recover a
malformed type before it makes the decision.

[CompilerLists](specs/CompilerLists.antt) gives the stop conditions
for all 26 contexts of `isListTerminator`. The [list inventory](CONTRACTS.md#compiler-list-calls)
links the 30 ordinary, bracketed and delimited calls to 23 contexts.
[ListAgreement](specs/ListAgreement.antt) checks their stop conditions
against the grammar. Some conclusions need a failed item test, as for
variable declarations and type parameters. The source and heritage
implications are one-way. The block, switch, class, type body and tuple
constructions use the corresponding equivalences. The inventory leaves
element parsing and error recovery to their own rules.

[ListDecision](specs/ListDecision.antt) relates nine more item tests
from `isListElement2` to fresh parses without cached nodes. The binding,
object member and type parameter loops each check the decision at the
actual cursor using the prefix established by that loop. A comma starts
an omitted array binding. A single dot starts an object member for error
reporting. For type parameters, `implements` is the only token satisfying
both the item and stop tests. A delimited list tries the item first.
Replacing it with `extends`, conflating object and array bindings, or
using enum member starts for object literals each broke a proof.

Enum members and heritage keywords have unconditional start equivalences.
The import attribute name result succeeds exactly on its start set.
Successful JSX attributes imply the start test. A valid start need not
supply the rest of the attribute. The rest-property comparison covers
the predicate alone because the compiler has no direct list call for it.

The variable list uses compiler-derived entry, omission and stop tests.
[VariableDecision](specs/VariableDecision.antt) proves that a list starts
an item before considering a stop. A contextual `of` can satisfy both.
The omission guard examines the next name under the current await and
yield flags, then a closing parenthesis. The keyword diagnostic applies
to kinds 83 through 166 in TypeScript. After the item test has failed,
kinds 119 through 166 are impossible and the smaller test in Rattle is
equivalent. The extractor also checks that the compiler passes no argument
to the element callback and enables definite assignment only outside a
loop initializer.

[NamespaceGrammar](specs/NamespaceGrammar.antt) distinguishes dotted
names, quoted external modules and global augmentations. A dot starts a
new declaration at the next name. An ambient declaration may end with a
semicolon. A braced declaration encloses a module block whose statement
prefix stops at a closing brace or EOF. EOF still requires a closing
brace and yields a diagnostic.
[NamespaceCorrespondence](specs/NamespaceCorrespondence.antt) proves the
eight outcomes against the parser. Reusing the outer mark after a dot
or emitting an ordinary block in place of a module block broke both
directions of the proof.

[PhraseResult.Namespace](specs/PhraseResult.antt) covers the twelve
exits of `module`. Under its kind precondition, `Ready cap 1` suffices to
avoid exhaustion. The result also characterizes the grammar at the
actual limit and gives stability of ordinary outcomes. On success
[NamespaceFields](specs/NamespaceFields.antt) recovers the child rows
given the earlier root mark, its prefix and a valid cursor. Changing
the body to read file-level statements broke the implementation proof.

[ModifierStart](specs/ModifierStart.antt) recognizes fifteen modifier
keywords and checks their following tokens and line breaks. In member
mode, `static` before an opening brace starts a block even across a
newline. A member `const` requires a modifier target on the same line.
Outside member mode it requires `enum`. [ModeAgreement](specs/ModeAgreement.antt)
proves both directions and supplies the verdict on all three returns
from `modifier_in`.

[ModifierPrefixGrammar](specs/ModifierPrefixGrammar.antt) divides a
modifier list into leading decorators, keywords, intervening decorators
and trailing keywords. A second `static` or a decorator after the trailing
keywords ends the list. Every item advances the token start. The prefix
remembers whether `async`, `export`, `default` or a decorator occurred.
[ModifierStages](specs/ModifierStages.antt) relates these four sections
to the numeric phases, recovers the flags and child requests in both
directions, and proves that the stopping condition excludes every
permitted next item.

[ModifierGrammar](specs/ModifierGrammar.antt) has three outcomes. A
maximal prefix yields the four flags. An unfinished decorator propagates
its diagnostic. An item without progress reports TS1128 at the current
token, subject to token diagnostic precedence.
[ModifierCorrespondence.projection](specs/ModifierCorrespondence.antt)
proves that a modifier list derives a given state and result exactly
when the full scan derives the same state and a result with that
projection. The projection preserves an error and selects `async` on
success.

[PhraseResult.Summary and ModifierList](specs/PhraseResult.antt)
characterize the state and value on all five exits of `scan_modifiers`
and `parse_modifiers`. Both contracts preserve ordinary results at
higher limits and exclude exhaustion under `Ready cap 1`. The latter
also supplies the full scan contract at the same end state, including
the other three flags on success.

[DecoratorGrammar](specs/DecoratorGrammar.antt) reads the significant
token after `@`. In an await context, an unflagged `await` carries TS1109
at its start. Existing token diagnostics keep their code and offset.
The grammar requests a left-hand side in decorator mode, propagates
failure and wraps a successful operand in a Decorator node. The
diagnostic can remain pending through a successful operand, so an
abandoned speculative parse can discard it. This differs from the Lean
rule that rejects the reserved operand immediately.

[PhraseResult.Decorator](specs/PhraseResult.antt) characterizes all three
returns from `decorator` at its actual limit. An ordinary result persists
at higher limits and `Ready cap 1` rules out exhaustion. On success
[DecoratorAgreement](specs/DecoratorAgreement.antt) pins the operand
span to the first significant token after `@` through the decorator end.

[ClassGrammar](specs/ClassGrammar.antt) reads the class keyword, an
optional name and type parameters before enabling await for an
exported class. It uses the heritage grammar for both declarations
and expressions. Each successful member must advance the cursor.
Only a closing brace or EOF stops the member list. EOF then fails
the required closing brace. A successful close restores the incoming
await flag and emits a ClassExpression or ClassDeclaration node
from the original mark.

[ClassCorrespondence](specs/ClassCorrespondence.antt) translates
each outcome in both directions. The member prefix proof preserves
all earlier calls when a later member fails. A missing closing brace
retains the state at the failure and leaves the class unfinished.

[PhraseResult.Class](specs/PhraseResult.antt) requires exact grammar
agreement on all eight returns of `parse_class`. The grammar fixes
the final parser state and result, including errors inside members.
Ordinary outcomes persist at higher limits. `Ready cap 1` rules
out depth exhaustion. [ClassFields](specs/ClassFields.antt) relates
the successful class node to its ordered children and source span.

[MemberStart](specs/MemberStart.antt) decides whether a class member
can start at the current token. A decorator or semicolon suffices.
The other cases follow a maximal modifier prefix. A keyword used as a
literal name may require a following token, while `get` and `set` can
begin a member without that test. Unterminated block comments and
non-text markers keep this route open for the scanner diagnostic.

[MemberStartProof](specs/MemberStartProof.antt) relates each prefix to
the lookahead loop and proves both directions of the final decision.
The `class_start` postcondition requires the grammar verdict. The
`decide` theorem gives existence and uniqueness on every valid state.
The `member-comment`, `member-marker` and `member-error` groups have
434, 400 and 304 cases across TS and TSX. An invalid member start
reports TS1068 before a later lexical error within that token. A
non-text marker following two keywords can still give different
results. With U+FFFD directly after the space in `class C{export default `,
Rattle reports TS1434 at byte 8 and the compiler reports TS1490 at
byte zero.

[ClassMemberGrammar](specs/ClassMemberGrammar.antt) separates twelve
alternatives, including failed names and missing members after modifiers.
[MemberChoice](specs/MemberChoice.antt) specifies which names introduce an
accessor or constructor and when a method must follow the name. A static
block enables await and clears yield. Only a successful block restores
those flags and closes a static block node. A field keeps the original
key token and the optional marker even after consuming the property name.

[MemberCorrespondence](specs/MemberCorrespondence.antt) proves that each
local derivation gives the specified child calls and that those children
suffice to rebuild the run. The index case uses
[IndexSignatureGrammar](specs/IndexSignatureGrammar.antt). Its bracketed
parameters clear the decorator await flag. A successful list restores
that flag before the annotation. The signature ends at a comma, an
explicit semicolon or a valid insertion point. The
[IndexResult](specs/IndexResult.antt) postcondition on `parse_index_signature`
covers both child failures and the decision to close node 182 or report
TS1005. An ordinary result persists at every greater depth limit.

All thirteen exits of `class_member` require
[PhraseResult.Member](specs/PhraseResult.antt). The static block has
separate exits for block failure and successful closure. At limit 256
the grammar derives a final state and result exactly when they match
the actual return. The proof covers errors as well as successful nodes.
An ordinary result survives larger limits. The
[member budget](specs/MemberBudget.antt) rules out exhaustion under
`Ready cap 1` for the starting state.

[FieldGrammar](specs/FieldGrammar.antt) starts after the property name and
optional question mark. A definite assignment marker can occur only
on the same line without that question mark. The annotation inherits
the enclosing flags. The initializer clears the generator, await and
no-in flags. Its failure keeps the failing state. A successful initializer
restores the flags before the terminator decision.

[FieldCorrespondence](specs/FieldCorrespondence.antt) translates both
ways, preserving the annotation and initializer calls up to the point
of failure. A same-line decorator or a call takes precedence over
termination. Explicit and inserted semicolons are separate cases.
A typed field without an initializer reports TS1442 for a missing
terminator. An initialized field reports TS1005. Both precede a later
scanner error inside a token and defer to a scanner error at the token
start or in an unterminated comment. The untyped name cases distinguish
a declaration keyword, a variable keyword, `is` and an ordinary name.

All four returns of `parse_field` require
[PhraseResult.Field](specs/PhraseResult.antt). The grammar determines
the result and parser state at the actual depth limit. An ordinary
answer persists at higher limits. `Ready cap 0` supplies enough room
to avoid depth exhaustion. [PropertyFields](specs/PropertyFields.antt)
describes the marker, type and initializer children of a successful
PropertyDeclaration node.

A property named `declare` without a type or initializer can finish
before the next member without consuming a semicolon. For example,
`class C{declare! T}` has two fields. The second starts at `T`.
The parser still checks for a same-line decorator or a call first.
AnTT proves that this extra success path preserves the parser state
at the end of the field. Lean's ordinary identifier rule requires a
terminator here. The `declare-field` group has 266 cases, including
escaped names, malformed following tokens and typed near misses.

The `field-names` and `field-terminator` groups exercise 240 and 340
TS and TSX inputs. Commits `89352b5b1` and `d7d2474b0` disagreed with the
compiler on 88 and 104 first errors in the respective groups. At
`e745be106` both groups match for tokens and trees. These comparisons
use TypeScript 5.9.3. TypeScript 6.0.3 gave the same reference results.
The grammar specifies Rattle's diagnostic selection. Lean's
`Full.fieldIssue` has a separate type-probe exception. Rattle does
not model that flag in the field rule. Lean's `fieldFinish` and the
Rust driver propagate scanner errors before testing the field rule.
For `class C{x:T 1e}` Rattle and both compiler versions choose TS1442
at byte 12. For `class C{static type T}` the compiler and Rattle report
TS2457 at byte 20. Lean's ordinary identifier check uses byte 15.

Run `node oracle.mjs tree field-recovery ../bazel-bin/typescript/tree`
for a separate set of 34 probes. At `e745be106` ten match. Both compiler
versions accept five forms such as `class C{declare! T}` in each dialect.
Rattle reports TS1434. The other fourteen differences concern spelling
suggestions such as `publik`, a comment after a keyword rejected by
class member lookahead, and a malformed number after `declare!`.
At `fc755662e` 26 match. The eight remaining differences concern TS1435
spelling suggestions. Rattle reports TS1434 at the same position.

[MethodGrammar](specs/MethodGrammar.antt) starts after the function
name or method head. Type parameters keep the outer context. Parameter
defaults and the block see the routine's own async and generator flags.
Parameter decorators and the return annotation enable await in an outer
await context or an exported declaration. The annotation keeps the outer
generator flag. A block takes precedence over semicolon insertion even
after a newline. A function expression always requires a block.

[MethodCorrespondence](specs/MethodCorrespondence.antt) proves that each
outcome has the specified child calls and reconstructs the method
derivation from those children. In the absence of `<`, uniqueness
forces the type parameter call to succeed without moving. The grammar
also requires that call to preserve the parser frame and restore depth
on success. The `method-context` group exercises 34 TS and TSX cases.
When a bad quote follows a signature, `parseDiagnostics` starts with
TS1002. The public syntactic diagnostics put the earlier missing body
first, TS1005 for a getter and TS1144 for an ordinary method.

[PhraseResult.Method](specs/PhraseResult.antt) requires exact grammar
agreement at all six returns of `parse_method`. This includes failures
in type parameters, parameters, the return annotation and the block,
a missing body, and successful completion. Every ordinary result
persists at higher limits. `Ready cap 1` excludes exhaustion.
[MethodFields](specs/MethodFields.antt) distinguishes a signature
alone from a signature followed by a block on successful parses.

[FunctionGrammar](specs/FunctionGrammar.antt) reads `function` and an
optional generator star. The star produces a leaf. A binding identifier
produces an Identifier leaf, including a contextual keyword in that
role. Only an expression or a default declaration can omit the name.
For a required name, a reserved word selects TS1359, a private identifier
selects TS18016 and other missing names select TS1003, subject to the
current token diagnostic. The method call carries the outer mark, the
expression or declaration kind and the async, generator and export flags.

[PhraseResult.Function](specs/PhraseResult.antt) gives exact grammar
agreement on all three returns from `parse_function`. Ordinary outcomes
persist at higher limits and `Ready cap 1` excludes exhaustion.
[FunctionFields](specs/FunctionFields.antt) relates the successful
star and name to their source positions. Rattle's node rows omit the
name context flags stored in Lean's function trees.

[DecoratedClassGrammar](specs/DecoratedClassGrammar.antt) starts at
`@` and requests all four modifier flags. If the scan fails beyond the
last consumed byte with TS1003, TS1005 or TS1109 and the next token
is not `class`, TS1109 at that byte takes precedence. A successful scan
without `class` gives the same error. Otherwise the class expression
inherits the export flag. In `x = @d export class extends B(await(p)) {};`
the argument is an await expression. Removing `export` makes it a call
to the identifier `await`. The same distinction applies to computed names.

[PhraseResult.DecoratedClass](specs/PhraseResult.antt) characterizes the
state and result on all six exits of `decorated_expression`. It preserves
ordinary results at higher limits and excludes exhaustion under
`Ready cap 2`. A successful class has the original decorator mark and
returns to the depth at the class keyword.

[DeclarationGrammar](specs/DeclarationGrammar.antt) chooses a declaration
from the token after its modifiers. The root mark precedes the modifiers.
The variable list starts at its own keyword. Function declarations inherit
all three async, default and export flags. A global augmentation keeps
its keyword for the module body. A module or namespace consumes it first.
[TypeDeclarationGrammar](specs/TypeDeclarationGrammar.antt) and
[EnumGrammar](specs/EnumGrammar.antt) make the child requests for aliases,
interfaces and enums explicit.
[DeclarationCorrespondence](specs/DeclarationCorrespondence.antt) preserves
those requests and the diagnostics for missing names and declarations.
Discarding the export flag or moving diagnostic 1146 from the end of
the modifiers to the next token broke the proof.

[TypeDeclarationCorrespondence](specs/TypeDeclarationCorrespondence.antt)
preserves type parameters and the results of both the heritage list and
the interface body. After the equals sign of an alias, `intrinsic` alone
uses a keyword node. A following dot requests a type. All eleven exits of
`type_declaration` require [TypeDeclarationResult](specs/TypeDeclarationResult.antt).
AnTT rejected a colon in place of the alias equals sign, an alias node
on an interface, an incorrect EOF offset for a missing name and TS1003
in place of TS1142 after a line break.

[EnumCorrespondence](specs/EnumCorrespondence.antt) relates each member
to its property name and initializer. The loop clears the enclosing
async, generator and no-in flags. It restores them before checking for
the closing brace, including at EOF. [EnumResult](specs/EnumResult.antt)
applies to all ten exits of `enumeration`. AnTT rejected a lost no-in
flag, a misplaced initializer start, a wrong missing-comma diagnostic
and an enum declaration node in place of a member.

Both contracts equate the returned state and result with a derivation at
cap 256. Ordinary answers persist at greater limits. Phase 3 of `Ready`
suffices for type declarations and phase 0 for enums.

[PhraseResult.Declaration](specs/PhraseResult.antt) applies to all
fifteen exits of `parse_declaration`. It gives the same state and result
as the grammar and preserves ordinary outcomes across depth limits.
`Ready cap 6` suffices to rule out exhaustion. The proof makes no
minimality claim. Dropping the default flag in the executable broke
the function-declaration proof.

[PatternGrammar](specs/PatternGrammar.antt) has four parts for
destructuring. A target is a name or a complete pattern. A list prefix
ends after the opening delimiter or a comma. A selected binding is a
shorthand name or a nested target. An element can add a default or
represent a hole in an array. A hole adds a zero-width row. The next
list prefix must advance past the comma.
[PatternCorrespondence](specs/PatternCorrespondence.antt) proves both
directions for all 17 cases, including exhaustion and failures in keys,
targets and defaults. Measuring progress before the comma or replacing
the end of a renamed key with its start broke both directions.

[PhraseResult.Binding and Element](specs/PhraseResult.antt) state exact
grammar results for all sixteen exits of `parse_binding` and
`binding_element`. Both require `Ready cap 1` for the non-exhaustion
guarantee. Every ordinary result is stable even without that premise.
Fixing the element contract to array mode failed all eight element
proofs. Starting a hole at the comma instead of the previous token's
end broke the implementation proof for elisions.

[KeyAgreement.Match](specs/KeyAgreement.antt) distinguishes a literal
key, an invalid name, a failed expression, a missing closing bracket and
a completed computed key. Inside the brackets the expression permits
`in`. After a successful expression, the closing bracket sees the
original restriction. Both changes of context are necessary for the
proof. A failed expression propagates its own state and diagnostic.
[PhraseResult.PropertyName](specs/PhraseResult.antt) covers all three
exits of `parse_property_name`, with the same depth premise as annotations.

[AnnotationProduction](specs/AnnotationProduction.antt) leaves the
cursor unchanged if the colon is absent. An ordinary annotation inherits
the conditional-type flag. A return annotation allows conditional types
and recognizes a predicate when a name valid in the current context
precedes `is` on the same line. Its type child ends before the predicate
node is appended. Ignoring the line break or including the parent in
that child broke both directions of the proof.
[ReturnTypeResult](specs/ReturnTypeResult.antt) covers all four exits of
`parse_return_type`. After a positive predicate test, emitting the name
must expose `is`, so the grammar always requests one type. It starts at the
original cursor for an ordinary return type or after `is` for a predicate.
Starting the child on the keyword broke both translations.
[PhraseResult](specs/PhraseResult.antt) gives all four exits of
`parse_annotation` and `parse_return_annotation` the exact grammar
result, stability across limits and non-exhaustion under `Ready cap 0`.

[InitializerProduction](specs/InitializerProduction.antt) leaves the
parser unchanged when there is no equals sign. With an equals sign,
the grammar requires a single assignment expression and permits an arrow
return annotation. Disabling that permission broke both translations.
[PhraseGrammar.InitializerResult](specs/PhraseGrammar.antt) covers
both exits of `initializer`, including a failed expression child.

[VariableProduction](specs/VariableProduction.antt) sequences the binding,
the optional same-line `!`, the annotation and the initializer.
[DeclaratorGrammar](specs/DeclaratorGrammar.antt) specifies which children
each outcome requires. A private name fails before the binding call.
A failed initializer still requires the preceding binding and ordinary
annotation. Substituting a return annotation here broke extraction and
replay. Allowing `!` after a line break broke three implementation
proofs. All five exits of `parse_variable` now characterize the final
state and result in both directions against this grammar.

[VariableListProduction](specs/VariableListProduction.antt) composes those
items, requiring progress after commas. Each rule is equivalent in both
directions to a recursive run, including failed child calls.
[VariableListGrammar](specs/VariableListGrammar.antt) factors out the
individual declarations. [VariableListAgreement](specs/VariableListAgreement.antt)
proves that the grammar requests exactly the same ordered calls as the
list derivation and reconstructs the list from those child runs.
Reversing the definite assignment flag on just the failed declaration
broke both proofs.
[PhraseGrammar.ListResult](specs/PhraseGrammar.antt) connects each of the
seven returns of `parse_variables` to exactly the grammar tree's result
and final state. A missing list bypasses the change to the `in` context.
For other lists the parser sets `no_in` for loop headers and restores
the enclosing flag at normal completion. Allowing `in` unconditionally
broke the proof of the initial list prefix.

The last item can leave a non-comma for its caller. For `var x y;`
Rattle's semicolon check rejects `y`, while TypeScript expects a comma
inside the list.
The projection omits list flags and the recovery tree.

[VariableResult](specs/VariableResult.antt) connects all five exits of
`parse_variable` and all seven exits of `parse_variables` to an exact
result at depth limit 256. At any limit the result includes a unique final
state and step. Successful results carry the compiler field layout under
the cursor premise. From a valid state, with a declaration head for the
list, the current depth plus seven plus eight times the source byte count
suffices for a result without depth exhaustion. The same result persists
at higher limits and agrees with ordinary results at any limit. Changing
the private name diagnostic, keyword threshold, close token or comma
broke both directions in separate AnTT trials.

[VariableStatement](specs/VariableStatement.antt) gives the inline
variable branch of `parse_statement` a grammar tree with a single
declaration list child. The four alternatives distinguish list failure,
a missing comma, a rejected terminator and a completed statement.
[VariableStatementAgreement](specs/VariableStatementAgreement.antt)
identifies the exact child and reconstructs the parent from its run.
Selecting the loop context on a rejected terminator broke both proofs.

[VariableBoundary](specs/VariableBoundary.antt) requires a compiler list
terminator before a successful variable statement consumes its semicolon
or uses insertion. Both direct and modified statements carry this condition.
[TerminalDecision](specs/TerminalDecision.antt) proves the exact cursor and
result of `eat`, `expect` and `semi`. For `var x y;` the statement proof
recovers a missing comma from the non-terminator. For `var x in y;` and
`var x => y;` the list ends and a semicolon is missing. Both cases give
1005 at byte 6, subject to scanner error priority. The relation models
diagnostic codes and offsets, without the message text or recovery nodes.

[DirectVariable](specs/DirectVariable.antt) uses the contextual declaration
test and excludes `const enum`. It accounts for entry to a deeper frame,
depth exhaustion and restoration on success. Its equivalence to a statement
run requires a valid state with sufficient depth, or an observed run at
that limit. [ModifiedVariable](specs/ModifiedVariable.antt) instead assumes
a successful modifier scan followed by a variable keyword. The list starts
there and the statement starts before the modifiers. The declaration proof
also classifies a failed scan and a different declaration head.

[DirectResult](specs/DirectResult.antt) and [ModifiedResult](specs/ModifiedResult.antt)
carry uniqueness and depth stability through the two entry contracts.
[CompilerEvidence](specs/CompilerEvidence.antt) checks both, including
the result on failure. Removing the enum exclusion, moving the origin
past the modifiers or substituting the old cursor after consuming a token
broke separate proofs. These are local results. They assume the child
relations, including scanner movement, and do not prove equivalence to
the compiler's recovery behavior. On `@dec await x;` and `@dec await using ;`
the pinned compiler throws an internal assertion failure. Rattle reports
1005 at byte 11 for the first input and accepts the second. Neither input
has a compiler diagnostic or returned tree to compare.

[VariableLoop](specs/VariableLoop.antt) checks all 13 exits of `parse_for`.
A successful initializer selected as a variable list and followed by a
valid delimiter ends at `of`, `in` or a semicolon. An awaited loop permits
only `of`. The proof uses the cursor before restoring the parser's `no_in`
flag and also covers failures after the delimiter. A missing delimiter
gives diagnostic 1005 subject to the scanner error priority in `issue`.
Reversing the await condition broke the header and error proofs.

[TypeLookahead](specs/TypeLookahead.antt) relates `starts_argument` to
the compiler's `isStartOfType()` on a valid cursor. The Rattle function
also accepts a comma. The extra case cannot change `expression_bound`
because a comma cannot start an expression. The fallback after `extends`
requires an expression start and a failed type start. Negative literals
need numeric or bigint lookahead. Inside parentheses the compiler also
accepts a closing parenthesis, parameter names, modifiers and decorators.
[ArgumentPrediction](specs/ArgumentPrediction.antt) proves termination
of repeated lookahead using the source length. A scanner advance supplies
both the width condition on opening parentheses and the token domain.

[GenericParameter](specs/GenericParameter.antt) composes the two private
Rattle functions with the caller's final node action. The entry condition
is a scanner token other than `>`. [ParameterHeadGrammar](specs/ParameterHeadGrammar.antt)
uses the modifier lookahead including `const`, stops before a second `static`
and selects a contextual name or a diagnostic. [GenericHead](specs/GenericHead.antt)
proves both directions under that entry condition. Dropping the token domain
admitted kind 167 in proof search. Changing the repeated `static` test from
126 to 125 broke both directions. All three returns of `type_parameter_head`
prove that the grammar determines the exact state and result, with no depth
error on a valid, fresh cursor. [GenericClause](specs/GenericClause.antt)
uses the conditional mode for each type constraint and default.
[GenericFallback](specs/GenericFallback.antt) proves the copy succeeds
after a successful expression and optional default. For
`type X<T extends (+x) = Q> = T;` the tree visits `Q` before `(+x)`.
Copying onto the rows from before the default broke the proof.

[GenericProduction](specs/GenericProduction.antt) proves equivalence
with the list run in both directions. The missing comma and missing
closing angle have the same diagnostic code. The grammar distinguishes
the expectations by the compiler's stop test. These probes used the
pinned compiler and the tree dumper. Offsets count bytes from zero.

| Source | Result | Compiler expectation on error |
| --- | --- | --- |
| `type T<implements> = T;` | Accepted | |
| `type T<T implements> = T;` | 1005 at 9 | `>` |
| `type T<T U> = T;` | 1005 at 9 | `,` |
| `type T<extends> = T;` | 1005 at 7 | `>` |
| `type T<?> = T;` | 1139 at 7 | Type parameter declaration |

[GenericGrammar](specs/GenericGrammar.antt) supplies the recursive grammar
body for `type-parameters`. It distinguishes an absent list, an empty list
and a trailing comma. Each item takes its modifiers and name from the head
grammar and its optional constraint and default from the tail grammar.
[GenericCorrespondence](specs/GenericCorrespondence.antt) proves that each
prefix starts the next head on a scanner token and that both translations
preserve the recursive calls. Keeping the calls from earlier items while
dropping those of a failing tail broke both directions.

[GenericItemResult](specs/GenericItemResult.antt) and [GenericResult](specs/GenericResult.antt)
prove a unique final state and step at a fixed depth limit. From a valid
state in the entry domain the bound in `RuleBudget` suffices to avoid
depth exhaustion. An ordinary result persists at higher limits. All five
returns of `parse_type_parameters` carry the list result, including
the successful field layout under the cursor premise. The proof uses
the existing modifier, unary expression and scanner relations. The
compiler inventory tracks the open dependencies separately.

[PhraseResult.TypeParameters](specs/PhraseResult.antt) also requires every
return to match the recursively expanded list grammar at depth limit 256.
A candidate parser state and result match the returned pair if and only if
the grammar derives them in the caller's conditional type mode. Hardcoding
that mode to `true` in the postcondition broke all five proofs. An ordinary
answer persists at larger limits. A valid, fresh cursor with the phase-zero
budget excludes depth exhaustion.

[ArgumentDecision](specs/ArgumentDecision.antt) connects `split_less`
to the compiler's scanner rescan. On a valid cursor, a shift opens an
angle at its first byte. [ArgumentProduction](specs/ArgumentProduction.antt)
relates the list run in both directions to an opening angle, a sequence
of types separated by commas and a closing angle. Each type is checked
in conditional mode. The grammar includes the empty list, a trailing
comma, missing delimiters, type errors and the progress check.

[ArgumentGrammar](specs/ArgumentGrammar.antt) separates the list from
the requested types. An empty list and a trailing comma both stop at
the closing angle. Only the latter has an earlier type request.
[ArgumentCorrespondence](specs/ArgumentCorrespondence.antt) preserves
all requests in both directions. A failed type retains its diagnostic
and conditional mode. A progress failure retains the successful type
before the comma. The production proof supplies a conditional type
derivation for each of these calls. Recovery of missing types in
speculative expression lists belongs to the separate `probe` goal.

All four exits of `parse_type_arguments` require both
[ArgumentResult](specs/ArgumentResult.antt) and
[PhraseResult.TypeArguments](specs/PhraseResult.antt). The second
postcondition equates the returned state and result with a derivation
in the recursive grammar at cap 256. Ordinary answers persist at
larger caps. [Ready](specs/DepthRoom.antt) at phase 0 excludes depth
exhaustion.

[ReferenceOrigin](specs/ReferenceOrigin.antt) checks the optional keywords,
import source, attributes and qualification. [ReferenceProduction](specs/ReferenceProduction.antt)
composes them with the type argument list and final tree action.
[ReferenceBranch](specs/ReferenceBranch.antt) identifies the selected
production even for early errors. On success it proves the exact root
kind. [ReferenceResult](specs/ReferenceResult.antt) attaches the grammar,
uniqueness and depth guarantees to all seven exits of `parse_reference`.
Both parsers have an ordinary answer at `RuleBudget.bound` from a valid
state and preserve ordinary answers at greater limits.

[NamedGrammar](specs/NamedGrammar.antt) covers the named branches of
`parse_base` and the missing type at EOF. Given the starting mark,
[`named-selection`](proofs/Arguments.antt) proves that a proposed parser
state and result have a [derivation](specs/NamedGrammarResult.antt)
exactly when the starting token selects this family and the pair equals
the actual return. The theorem uses the combined postconditions of
`parse_base`. It applies at the parser's limit of 256. Ordinary answers
persist at higher limits. [Ready](specs/DepthRoom.antt) at phase 0 rules
out depth exhaustion for the selected family.

[NamedCorrespondence](specs/NamedCorrespondence.antt) proves that each
lookahead outcome requests the same children in both directions. The
following helpers each require their own grammar postcondition on every
return, including errors.

| Parser | Exits | Grammar | Sufficient phase of `Ready` |
| --- | ---: | --- | ---: |
| `parse_attributes` | 5 | [Import type options](specs/ImportOptionsResult.antt) | 6 |
| `parse_reference` | 7 | [Qualified names, queries and import types](specs/ReferenceGrammarResult.antt) | 0 |
| `parse_jsdoc_function` | 6 | [JSDoc parameters and return annotation](specs/DocFunctionResult.antt) | 0 |
| `parse_assertion` | 3 | [Assertion subjects and the optional type after `is`](specs/AssertionGrammarResult.antt) | 0 |

AnTT rejected changes that dropped a failed type argument request, replaced
TS1003 with TS1110 for a missing query name, allowed a stalled JSDoc list
to continue or used an ordinary annotation for its return. It also
rejected changes to the parser that consumed `as` in place of `is` or
let the `asserts` lookahead cross a line break.

[ObjectTypeGrammar](specs/ObjectTypeGrammar.antt) distinguishes mapped
types from ordinary type literals. For a call of `parse_base` with the
starting mark, [`object-selection`](proofs/Arguments.antt) proves that a
proposed state and result have a [derivation](specs/ObjectTypeResult.antt)
exactly when the first token is `{` and the pair equals the return value.
The theorem uses the generated contract at cap 256. Ordinary answers
persist at higher limits. Phase 0 of `Ready` excludes exhaustion.

[MappedDecision](specs/MappedDecision.antt) looks past a sign or
`readonly` to decide whether to parse a mapped type. For example,
`{ [K in T as U]: V }` requests the constraint, remapped key and value
type. [MappedGrammar](specs/MappedGrammar.antt) also requests any
remaining members. A failed member propagates its state and diagnostic.
Only success adds a mapped type node. An ordinary literal such as
`{ [k: string]: V }` takes the other branch and builds a type literal
node on success.

| Parser | Exits | Grammar | Sufficient phase of `Ready` |
| --- | ---: | --- | ---: |
| `parse_signature` | 7 | [Signatures, accessor bodies and terminators](specs/TypeSignatureResult.antt) | 1 |
| `parse_member` | 10 | [Member choice, optional names, annotations and initializers](specs/TypeMemberResult.antt) | 1 |
| `parse_members` | 3 | [Member list and closing brace](specs/TypeBodyResult.antt) | 1 |
| `parse_type_body` | 2 | [Opening brace and member list](specs/TypeBodyResult.antt) | 0 |
| `parse_mapped` | 10 | [Mapped types and trailing members](specs/MappedResult.antt) | 0 |

All 32 exits require grammar postconditions, including errors.
[TypeMemberStart](specs/TypeMemberStart.antt) specifies how modifier
lookahead treats line breaks and punctuation. [TypeBodyGrammar](specs/TypeBodyGrammar.antt)
requires each successful member to advance the next token's start or
report TS1128. AnTT rejected twelve deliberate changes, including using
the class method kind for a type member, changing the annotation mode,
expecting `]` instead of `}`, swapping `as` for `in` on a failed remap and
creating a literal node after a failed body.

[ReferenceSite](specs/ReferenceSite.antt) proves the optional argument
operation at each reference or import site reached. Absence preserves
the whole parser. A line break prevents the operation. On the same
line `C<<A>() => A>` and `typeof import("m").C<<A>() => A>` can split
the shift. Plain `typeof C` only tries a literal `<`. These proofs use
the existing entity and attribute grammars and stop at the first error.
The expression and JSX callers have separate rules. Replacing the shift
token, dropping the line guard, disabling conditional types in the list
or returning a reference node for an import each broke a proof.

[OperandProduction](specs/OperandProduction.antt) gives recursive rules
for `keyof`, `unique` and `readonly`. [OperatorBranch](specs/OperatorBranch.antt)
requires the requested operator to match the current token and relates
the `infer` branch to the dedicated parser. [InferSite](specs/InferSite.antt)
exposes the parameter result before the enclosing node is built. It
proves that an identifier followed by the constraint trial determines the
entire parameter state, including either failure. Replacing the parameter
node kind with the enclosing kind broke both proof directions.

[InferConstraint](specs/InferConstraint.antt) records the trial after
`extends` with conditional types disabled. In conditional mode a
following `?` rolls back the constraint. The caller sees the parser
state before `extends`, but the grammar still requires the child that
reached the question mark. The [constraint result](specs/InferConstraintResult.antt)
applies to all four returns of `infer_bound`. Using the restored position
as the child's endpoint broke both proof directions. Testing for a colon
in the parser broke the rollback proof.

[InferGrammar](specs/InferGrammar.antt) starts the parameter node at the
name and the enclosing node at `infer`. A missing name stops before the
constraint. A rejected constraint keeps the child's diagnostic and
state. [InferGrammarResult](specs/InferGrammarResult.antt) applies to all
three returns of `parse_infer` at an `infer` token. Starting the parameter
at the keyword or dropping the failed child broke verification.

[PostfixProduction](specs/PostfixProduction.antt) starts with the local
atomic type rule. It then applies array, indexed access, nullable and
non-nullable suffixes in source order. A line break stops the loop.
[SuffixDecision](specs/SuffixDecision.antt) leaves a question mark for
a conditional when the next token starts a type. [IndexProduction](specs/IndexProduction.antt)
distinguishes an empty bracket pair from a type followed by a required
closing bracket. Changing the lookahead position, the indexed access
kind or the nullable kind broke verification. The postfix result is
independent of the enclosing conditional flag. The tree projection
retains node kinds, spans and children. It omits the compiler's separate
operator property and JSDoc postfix boolean.

[OperandResult](specs/OperandResult.antt) covers all eight returns of
`parse_operand`, including depth exhaustion, a child error and a failed
progress test. The answer is unique at each budget. An ordinary result
persists at higher budgets and agrees with ordinary results at lower
budgets. The sufficient condition is `Ready cap 2 a` for operands and
`Ready cap 0 a` for bracket access, `infer` and its constraint at their
respective entry points. The full Rattle theorem build and all 96
uncached unit tests passed at `be45e42b2`. The additional compiler
links at `d9482c680` passed focused proof checks. The production report
counts 20 local links at that revision. All still depend on helpers
without a local link. The diagnostic differences on malformed trials
remain outside these local grammar theorems.

[IndexGrammar](specs/IndexGrammar.antt) requests no child for `T[]`.
For `T[K]` it requests a type with conditionals enabled and retains the
request even if the closing bracket is missing. [IndexGrammarResult](specs/IndexGrammarResult.antt)
covers the five exits of `parse_index_type` at an opening bracket.
Using an indexed access node for an array or disabling conditional
types in the child broke verification.

[OperandCorrespondence](specs/OperandCorrespondence.antt) proves that
the [recursive grammar](specs/OperandGrammar.antt) and the parser rules
require the same children. Each bracket suffix contributes its request
after the preceding chain. A stalled suffix keeps those requests and
reports TS1128 or the current token error. The proof failed when the
index child was dropped on a stall or when an unchanged position no
longer counted as a stall.

[OperandGrammarResult](specs/OperandGrammarResult.antt) gives all eight
returns an exact state and result at depth limit 256, with the same
stability and sufficient depth bounds as the local contracts. Outside
the operator and `infer` branches, both conditional modes satisfy the
same postfix grammar. Forcing one mode for the entire operand broke the
proof.

For non-array types, `parseNonArrayType` has 33 explicit token labels.
[The compiler table](specs/CompilerKinds.antt) describes 50 successful
token and root combinations. It tracks the shared branches for `*=` and
`??`, type predicates, paired primitive and reference paths, and
mapped and literal object types. A leading minus requires a negative
numeric or bigint literal on success. A missing reference produced
during recovery is outside the table. [KindAgreement](specs/KindAgreement.antt)
proves both directions on the explicit labels, and `parse_base` requires
membership on success. Allowing a type reference for `void` in the
compiler table broke this proof.

[CompilerAtoms](specs/CompilerAtoms.antt) derives predicates from the
pinned compiler’s branch bodies and checks their lookahead helpers.
[AtomicProduction](specs/AtomicProduction.antt) composes those tests with
the child parses. [BaseProduction](specs/BaseProduction.antt) handles the
recursive prefix `!`. A failed child keeps its parser state. Only success
restores the parent depth and closes the node. [BaseResult](specs/BaseResult.antt)
proves uniqueness, stability of ordinary answers and a sufficient depth
condition of `Ready cap 2 a`. The [base-selection proof](proofs/Arguments.antt)
takes Rattle’s generated record of `parse_base` postconditions and the
equality of the supplied mark with the entry mark. It derives that result
at the implementation limit of 256 for every return. Replacing the
invalid-token clause with reflexivity broke the proof. The full Rattle
build and all 96 uncached unit tests passed at `8c9a6862d`.

[AtomicGrammar](specs/AtomicGrammar.antt) combines the named, literal,
object, tuple, template and [grouped](specs/GroupedGrammar.antt) forms.
[BaseGrammar](specs/BaseGrammar.antt) adds recursive `!` prefixes.
[BaseCorrespondence](specs/BaseCorrespondence.antt) proves that a child
derivation is required by the grammar exactly when the linked parser
rule requests it. This includes errors and depth exhaustion.
[ProductionTransfer](specs/ProductionTransfer.antt) transfers the
unique result and depth guarantees through equivalence at every limit.

With the entry mark, [atomic-selection](proofs/Arguments.antt) proves
that the parser returns a proposed state and result if and only if
[the recursive grammar](specs/BaseGrammarResult.antt) derives them at
256. The proof failed when a nested prefix lost its child requests,
when the type after `this is` began on `is`, when `??` advanced by a
whole token, and when TS1110 moved from the preceding token end to
the start of an unterminated block comment.

[AtomBranch](specs/AtomBranch.antt) proves both directions for each
guarded action, including the signed numeric literal after a successful
lookahead, parentheses, the receiver and JSDoc prefixes. For a minus
without a following number or bigint, the compiler takes its reference
fallback. The local grammar rejects directly. The signed-literal theorem
does not cover that recovery path. Changing the prefix unary node kind
from 225 to 224 broke both directions.

[AssertionProduction](specs/AssertionProduction.antt) uses the identifier
test after type entry clears the yield and await contexts. The token bound
for the subject follows from the actual scan after `asserts`.
[AssertionResult](specs/AssertionResult.antt) covers all three exits of
`parse_assertion`, with `Ready cap 0 a` sufficient at an `asserts` token.
[ReceiverSite](specs/ReceiverSite.antt) follows the intermediate `ThisType`
node in both callers. Ordinary `this is T` requires `is` on the same line.
An assertion subject tests only the token. Imposing the line test there,
or changing the reserved-word diagnostic from 1359 to 1003, broke the
corresponding proofs. These are first-error rules. Compiler recovery,
including rescanning invalid identifiers, remains outside their scope.

At `0d112f8bb` the production report counted 29 local links. All still
had dependencies without their own links. The tuple, template, object
member and JSDoc function branches still relied on operational child
contracts. The additional links after `8c9a6862d` passed focused proof
checks.

For primary expressions, the generator extracts the 21 explicit token
labels from `parsePrimaryExpression` and maps successful actions to 23
token and root pairs. This includes the rescan for slash and slash-equals,
the template fallthrough, both async alternatives, and both forms of
`new`. The decorated expression maps to a class on success. AnTT proves
the table equivalent to the [local lead relation](specs/Roots.antt) on
the explicit labels. The actual `parse_primary` contract requires it for
successful calls on those tokens. Changing the slash result to a string
literal failed `KindAgreement.primary`. This table excludes the fallback
identifier and the earlier dispatch on `import`.

After modifiers, the compiler's `parseDeclarationWorker` has 15 token
labels and 18 possible token and root pairs. [The extractor](compiler.mjs)
follows grouped cases, import alternatives and the second switch after
`export`. [KindAgreement](specs/KindAgreement.antt) proves the table
equivalent to the grammar's dispatch categories and identifies the
fallback domain. [DeclarationKinds.checked](specs/DeclarationKinds.antt)
ties a successful `parse_declaration` to an actual modifier run and
the compiler entry for the next token and final root. Changing the
expected root for `type` from 266 to 265 broke both proofs. The table
does not decide when lookahead should enter a declaration, which
modifiers are legal or which export alternative should succeed.

[rules.tsv](rules.tsv) tracks the implementation one production at a time.
Each row names the function, scope, checked clauses and an AnTT definition
that constructs the local derivation or its enclosing rule. For example,
`TemplateDriver.total` evaluates substitutions in the template loop.
These references help locate the proof. A local construction may require
child evaluators, an admissible opening token or a caller-supplied mode.
[StatementInduction](specs/StatementInduction.antt) supplies the recursive
evaluators. The [rule budget theorem](specs/ProductionBudget.antt) states
the entry conditions for complete linked calls. The inventory checks that
the definitions exist. AnTT checks their types and the actual parser's
contracts. See [known differences](#known-differences) for gaps relative
to the pinned compiler.
The scope records what the statement of a local contract covers.
The current library has 365 functions marked total, each with a
postcondition. All 128 tracked rules have grammar clauses, including
`pass`, `preview`, `probe`, `prepare` and `reparse`, which return a
parser alongside a step. The inventory places 116 under composition and 12 under terminal. Every
primary alternative now requires a terminal transition or the matching
child derivations. These counts describe the form of the contracts.
Uniqueness for file derivations follows from `FileProof.exact`.
Completeness relative to TypeScript 5.9.3 remains open.

- `terminal` gives the token choice, diagnostic and state transition for
  both outcomes, relative to the input parser and the lookahead relation.
- `composition` describes the production through its terminals and
  child calls, including errors. Its guarantees depend on those child rules.
- `success` gives a derivation on success only.
- `dispatch` constrains the alternatives named by its contracts. Other
  alternatives may have only a root, span or state guarantee.
- `pending` still needs the body grammar. Bounds and termination can
  already be proved for such a function.

[Goals](specs/Goals.antt) defines the same 54 kinds of recursive call at
every budget. Each records the states and, when applicable, the result.
[Links](specs/Links.antt) reexports these names and specifies which calls
each local derivation needs. `Calls` collects those obligations.
For a list it combines the obligations of the preceding items with those
of the next element. A shorthand property requires a run for its default
expression only when the equals token is present. `Satisfied` packages
the corresponding runs and `supply` proves that every requested child
has a run. The list invariants retain these proofs through each comma.

The denominator includes free parser functions returning `Step` and all
functions with recursive measures, including speculative calls. This cannot
detect TypeScript alternatives missing from the implementation. The guard
checks references in both directions between this inventory and those
functions. Rattle checks the referenced contracts. For example, the file
theorem requires recursive expression derivations for an expression
statement at file level or inside a chain of blocks. In
`f({ x: (a + b) })[i];` these obligations include the call arguments, the
object member, its parenthesized expression, both operands of the addition
and the subscript. A rejected right operand requires a failure derivation.
In `(function(){ ({ m(){ f() } }) });` the proof now follows the
function and method blocks down to the inner call. A method signature
ending in a semicolon has no such block obligation.
In `(class extends f() { [g()] = h(); static { i() } });` the
proof requires all four calls. The class prefix carries the base run,
then adds the field's computed name and initializer, then the static block.
In `for (let a = f(), b = g(); h(); i()) if (j()) k(); else l();`
the required runs include all seven calls. The loop disables `in` for
the variable list, enables it for the test and increment and restores
the enclosing mode before the closing parenthesis. A failed initializer
requires the preceding list prefix and the failed operand run.

For `<T>x as A satisfies B`, the unary rule requires the derivation of
`T` and the precedence loop retains those of `A` and `B`. Reversing the
assertion type’s input and output states broke the unary proof. Requiring
a cast type to start on its operator broke loop preservation.

The [type entry proof](specs/TypeStart.antt) excludes the empty type
before the closing angle in `<>[]`. Both parsers report 1110 at that angle.
The entry relation alone can refuse an ordinary type name with no lexical
issue. The file proof also requires the recursive type derivations. Two
whole-file derivations must now agree on the result.

[Forest.Means](specs/Forest.antt) relates a postorder interval to a
sequence of ordered trees. Its last node determines the boundary between
preceding siblings and the node's children. Both parts have recursive
interpretations. Each tree retains the node kind and byte range. The
`unique` theorem proves the interval determines the entire view, and
`layout` gives the child interval at every node of a complete forest.
For `{{;}}`, the first three rows with subtree starts 0, 0, 0 have the
nested interpretation. Changing only the last start to 1 cuts into the
inner block. AnTT refutes that layout. Trying to refute the original
layout failed. The earlier structural checker accepted both arrays.

[ForestGrowth](specs/ForestGrowth.antt) proves that preserving earlier rows
preserves their interpretation. Appending a forest and wrapping it with a
parent compose without changing any earlier sibling. The `grows` proofs in
[BlockGrammar](specs/BlockGrammar.antt) and [StatementGrammar](specs/StatementGrammar.antt)
apply this to every production of the two smaller source grammars.
`completed` appends EOF and the file root and obtains the layout of all rows.
Starting that root at the end of the body broke the proof.

[Growth](specs/GrowthAt.antt) states a separate obligation for the raw parser.
Every successful goal appends a forest, or finishes a forest that began
at an inherited mark. A switch may have both a case block and a clause open.
Failed goals have no tree obligation. The [inventory](CONTRACTS.md#raw-syntax-tree-construction)
tracks the 53 local steps separately. [RunGrowth](specs/RunGrowth.antt)
proves them together by structural induction over all 54 kinds of run at
any depth limit. The rejection-only case is trivial. Each successful file
derivation preserves earlier rows and appends a forest, including the EOF
and file root. Moving the root's first child past the statements broke
verification. The construction proof does not assume a tree check.

[SequenceGrowth](specs/SequenceGrowth.antt) proves
the local step for comma sequences. The left expression, comma leaf and right
expression form a forest before the binary root closes it. Omitting the comma
broke composition.

[BinaryGrowth](specs/BinaryGrowth.antt) composes both operands across a
rescanned operator. Removing its leaf broke the proof at the start of the
right operand. [AssignmentGrowth](specs/AssignmentGrowth.antt) also covers
both branches of a conditional, delegated yields and arrows. An arrow closes
over the forest that starts before its signature.

[StatementGrowth](specs/StatementGrowth.antt) connects groups, labels and
required statements to block construction. [FlowGrowth](specs/FlowGrowth.antt)
covers control flow and handlers. Starting a catch clause after its binding
broke the proof that the clause includes the binding and the block.

[DispatchGrowth](specs/DispatchGrowth.antt) selects the successful child
in both statement modes. [LoopGrowth](specs/LoopGrowth.antt) separates the
initializer, test and increment at the two semicolons. [SwitchGrowth](specs/SwitchGrowth.antt)
keeps distinct marks for the case block and the current clause. Using the block
mark to finish a clause failed verification.

[JsxGrowth](specs/JsxGrowth.antt) constructs the attribute list and child
forest separately, including spreads, text rescans, generic arguments and
nested elements. Moving a closing tag’s child boundary to the opening tag
broke the proof.

[ProbeGrowth](specs/ProbeGrowth.antt) composes type arguments and arrow
signatures only on commitment. A declined probe uses the saved parser state.
Removing the rollback equality broke the proof for type arguments.

[PrimaryGrowth](specs/PrimaryGrowth.antt) covers lists, literal leaves,
constructor calls and regex rescans. [ChainGrowth](specs/ChainGrowth.antt)
extends the same forest across call and member suffixes before
[UnaryGrowth](specs/UnaryGrowth.antt) handles prefix and postfix operators.
Omitting the optional chaining token broke the suffix proof.

[TemplateGrowth](specs/TemplateGrowth.antt) wraps each substitution with
the following rescanned token. It covers tagged and untagged expressions
and provides the corresponding lemma for template literal types. Starting
a span after the substitution failed verification.

[ModuleGrowth](specs/ModuleGrowth.antt) connects import clauses, aliases,
export bindings and sources. [SourceGrowth](specs/SourceGrowth.antt) handles
import attributes and options. Including the preceding `type` keyword in a
star export’s namespace node broke [BindingListGrowth](specs/BindingListGrowth.antt).

[ModifierGrowth](specs/ModifierGrowth.antt) handles the same decorator
sequence for both modifier summaries. [PropertyGrowth](specs/PropertyGrowth.antt)
includes computed keys, object methods and shorthand initializers. Omitting
the optional and definite assignment suffixes broke its key proof.

[AnnotationGrowth](specs/AnnotationGrowth.antt) handles predicates, assertion
signatures and intrinsic aliases. [DocGrowth](specs/DocGrowth.antt) covers
JSDoc function arguments and results. Moving the optional parameter’s start
past its type broke verification.

[MethodGrowth](specs/MethodGrowth.antt) and [MemberGrowth](specs/MemberGrowth.antt)
track signatures, bodies and fields from their starting marks.
[ClassGrowth](specs/ClassGrowth.antt) keeps an extra boundary while a
heritage clause is open. An empty forest in place of its bases failed
verification.

[BindingGrowth](specs/BindingGrowth.antt) constructs nested targets, omitted
elements and bindings with defaults. Starting an element at the initializer
excluded its target and failed verification. [ParameterGrowth](specs/ParameterGrowth.antt)
and [VariableGrowth](specs/VariableGrowth.antt) use these same targets.

[GenericGrowth](specs/GenericGrowth.antt) constructs type parameters with
ordinary bounds or temporary expression trees. The fallback uses the copying
theorem after parsing the default. Omitting the copied forest broke verification.

[TypeMemberGrowth](specs/TypeMemberGrowth.antt) constructs signatures and
member lists. [TypeDeclarationGrowth](specs/TypeDeclarationGrowth.antt)
uses them in interfaces and mapped types. Dropping the bound before the
remapped key failed verification.

[DeclarationGrowth](specs/DeclarationGrowth.antt) connects modifiers to each
declaration, including enum members and nested namespaces. Starting the
namespace block before its name broke verification.

[TupleGrowth](specs/TupleGrowth.antt) shows that the optional-element rewrite
targets a newly built row and preserves every child interval. A trial setting
its first child to zero failed at the relabelling lemma.

[ReferenceGrowth](specs/ReferenceGrowth.antt) constructs qualified names,
type queries and import types, including options and generic arguments.
Omitting the argument rows failed verification.

[AtomicGrowth](specs/AtomicGrowth.antt) connects base types, including
recursive non-null prefixes and contextual rescans. Leaving out the unary
node inside a negative literal type broke verification.

[UnionGrowth](specs/UnionGrowth.antt) constructs unions and intersections
with the same separator proof. It handles callable types, inference with
rollback and both arms of a conditional type. Reusing the true arm after
the colon failed verification.

[Cursor](specs/Cursor.antt) bounds the preceding end and current token and
places EOF at the source length. A move preserves these bounds and the
source length and never decreases the preceding end. The local lemmas
cover ordinary transitions, bounded resets, splitting a shift and rescanning
a greater-than operator. Extending an equals suffix by two bytes instead
of one broke the rescan bound.

Every valid cursor has a raw scan from the preceding end at the same
token start. Its end and kind also agree unless the parser splits `<<`,
reopens a type argument list at a comma during recovery or rescans `>`.
For `>=`, `>>`, `>>>`, `>>=` and `>>>=`, `combined` proves that the
raw token is a single `>` and the current kind and end match the
longest operator in the source. [SymbolDriver](specs/SymbolDriver.antt)
rules out all five compound tokens in an ordinary scan.
The `delimiter` equivalence proves both presence and absence of ordinary
delimiters against an independent scan. Treating raw `<<` as an ordinary
delimiter broke the reverse implication.
Every kind above EOF has positive width.
Consuming one strictly increases the preceding end. These properties
apply to successful steps with a valid starting cursor.

[Tracking](specs/Tracking.antt) pairs the rows with a cursor at each
boundary. [Transitions](specs/Transitions.antt) proves the same primitives
for two obligations. The first is forest growth, and the second adds
preservation of the cursor invariant. This lets both proofs share the
same composition and node construction steps. The induction in
[RunGrowth](specs/RunGrowth.antt) now gives both results for all 53
successful cases at any depth limit. The prefix theorem carries them up
to the lookahead before EOF. The file theorem includes the final advance
and root. The cursor result assumes a valid entry point. The row result
needs no such assumption.

This distinction matters for punctuation and speculative parses. Treating
a loop separator or an `extends` keyword as a no-op failed the cursor proof.
The parser reads an expression constraint into a temporary arena, parses
the default and then copies the temporary rows. The cursor proof follows
the read order. The tree proof follows the copy order. Omitting the first
read failed verification.

For [binary expressions](specs/BinaryGrowth.antt), the same rows can
have a different lookahead after rescanning. Treating that rescan as
identity failed the cursor proof. The stronger local obligations also
cover unary expressions, assignments, arrow probes and type arguments.

[ForestCheck](specs/ForestCheck.antt) proves the invariant for checking a
child interval backwards. If every earlier node has a valid layout,
removing the rightmost child preserves and reflects validity of the
remaining interval. A child beginning before the lower bound refutes
the whole interval. Rejecting equality too broke that lemma.

The [checker](src/check.rt) enforces this layout for every node. Its
`children` loop starts at the parent's index and jumps to the first
row of each preceding subtree. The index strictly decreases because
the child has already been checked. The loop succeeds exactly when the
whole interval before the parent is a forest. Changing the runtime
comparison to reject equality failed the loop and return proofs.
The public regression test checks `{{;}}` before and after corrupting the
outer block's subtree start. The check concerns row boundaries. It
does not require that every child span fit inside its parent's span.

[TreeMeaning.decode](specs/TreeMeaning.antt) constructs the recursive
view guaranteed by the `interpreted` postcondition of `parse_checked`.
The only root is a source file. Its children are statements followed by
a childless EOF at the source length. The proof builds the statements
from left to right, using the checked layout for each statement's children.
Uniqueness covers every nested kind, child order and byte range. Changing
the expected source-file kind from 308 to 307 broke the proof. This view
describes the checked output. It does not independently classify each
child's role within its production.

[TreeShape.Well](specs/TreeShape.antt) bounds every span and classifies
the children of every binary expression at any nesting depth. There must be
exactly three. The left operand starts at the expression’s start, the right
operand ends at its end, and the intervening operator is a leaf. Neither
operand may overlap the operator. The independent operator list agrees with
the precedence and assignment test. Adding the JSX token `</` broke this
equivalence. The proof constructs the three subtrees from the row indices
and uses uniqueness of the forest interpretation.

[ViewCheck.valid](specs/ViewCheck.antt) derives every check on the postorder
rows from the recursive view. It splits a binary expression three times and
uses the empty operator children to locate both operand roots. Dropping the
condition on overlap with the right operand broke this reconstruction.
The definition of checked acceptance below needs no premise that the array
passed the row checks.

For arbitrary node arrays, the `recursive` postcondition of `check` gives
equivalence with [ViewCheck.Checked](specs/ViewCheck.antt). The forward
direction uses the source-file root’s child layout and removes the last
child to obtain the body forest. It allows arbitrary body kinds here.
The statement classification comes from parsing. Weakening EOF start
equality to an upper bound broke both checker results. The same change
to EOF end still verified because the start is already the source length
and all spans are ordered and bounded.

[TreeEncoding](specs/TreeEncoding.antt) converts a recursive forest to
postorder rows. The prefix determines the next subtree's first index.
Encoding and interpreting a complete forest are inverses. Encoding a
subtree starting at a nonzero index reconstructs exactly the prefix
through that subtree. Counting the index before the preceding siblings
failed the inverse proof.

[Fields](specs/Fields.antt) composes field results in order. Even after an
arbitrary prefix of rows, the appended rows determine the new forest
uniquely. Reversing two fields failed the composition proof.
[ItemActions](specs/ItemActions.antt) proves that a nonempty loop
initializer produces an expression or a variable declaration list.
A sequence produces an expression and a required body produces a
statement. These results fix each root's start and end. Substituting
the single variable declaration kind for the list failed verification.

[Slots](specs/Slots.antt) specifies an optional child followed by a
delimiter. If the next significant token is that delimiter, the field
is empty. Otherwise one subtree starts at the next token, and a scan
from the subtree's end must find the delimiter. Substituting its start
failed verification. The token observations record a scan mode. Absence
is relative to that mode. With the same source and offset, two modes
can only disagree when one sees a star ending before or at the next
token's start. For a delimiter other than star or EOF, `unique` uses
the combined children and the lower bound on the next child's start
to identify the field, delimiter end and remaining children. The loop
proof builds those bounds from the required body back to the first
field. The `for await` proof uses the required opening parenthesis.
[PropertyFields](specs/PropertyFields.antt) uses the distinction between
a colon and an equals sign to separate annotations from initializers.

[LoopSlots.Classic](specs/LoopSlots.antt) specifies the four fields of a
classic `for` statement using the source, restart offset and tree spans.
The opening parenthesis, two semicolons and closing parenthesis delimit
the optional initializer, condition and incrementor. The required body
starts at the next significant token. The projected rows alone cannot
disambiguate `for (x;;);` and `for(;x; );`.

[LoopAction.parse](specs/LoopAction.antt) relates these fields to the
exact rows appended by a successful classic iteration at any budget.
The [parse_for](src/parser/statement.rt) postcondition specializes the
proof to 256. It assumes a valid cursor and forest prefix, a mark at
the entry point and the `for` keyword. It applies when the result kind
is 249. Reversing the initializer and condition in the encoding or
confusing the condition and incrementor in the uniqueness theorem
failed verification.

[EachFields](specs/EachFields.antt) specifies the other two forms.
[EachAction](specs/EachAction.antt) proves that a `for...in` or
`for...of` parse produces a unique optional `await` leaf, initializer,
right-hand expression and statement body in that order. The modifier
must be absent for `in`. The [token proof](specs/OptionalToken.antt)
identifies its byte span when present. Requiring the `in` separator
for `of` failed verification, as did reversing the leaf span.

[StatementAction](specs/StatementAction.antt) gives each statement its
own recursive result, with a root kind allowed by the first token. The
parser must append exactly that result's encoding to the preceding rows.
The statement list composes these actions without a final array as input.
[FileAction.Program](specs/FileAction.antt) adds the initial scan, clean
completion, EOF leaf and file root. For every budget, a successful grammar
derivation produces precisely the encoding of such a program. Every such
program gives a successful derivation. Two programs on the same input and
in the same language mode have equal trees even at different budgets.
This proves uniqueness conditional on success.

Both public entry points have an [actions](specs/ActionResult.antt)
postcondition. For any proposed recursive tree, the raw parser returns
its encoding exactly when the grammar gives that tree at every budget
of at least 256 and agrees with it on every successful run at any budget.
The checked parser additionally requires `Well` for the source length.
The converse for arbitrary arrays also requires equality to the encoding.
Consequently an array that encodes no tree cannot be a successful result.
The [document](specs/FileFields.antt) required by both postconditions
starts scanning at zero, checks the start of every top-level statement
from the preceding end, and observes EOF from the final statement's end.
[LoopDispatch](specs/LoopDispatch.antt) proves that a statement of kind
249, 250 or 251 must come from the iteration rule. Including 252 failed.
For all three top-level loop forms the document requires a unique
assignment of the children to their fields, including the optional
`await` token of a `for...of` loop. Restarting at zero for each loop
or treating both `in` and `of` as kind 250 broke verification.
[StatementPath](specs/StatementPath.antt) extends this guarantee to
statement lists reached by descending through blocks. The retained-run
theorems also cover statements in switch clauses and control bodies.

[StatementView.prefix](specs/StatementView.antt) interprets an advancing file
prefix in a checked array that preserves its rows. Each top-level subtree has
a successful grammar run between the corresponding parser states. Its final
row gives the kind, the start of the first token, the preceding end at return
and the index where the statement began. Its children occupy exactly the rows
between that index and the root. Substituting the end of the preceding token
for the start of the first token broke the proof. The same sequence and view
replay at any larger budget. The number of statements is bounded by the
distance in bytes between the initial and final lookahead starts.

The checked parser’s `consumed` postcondition is an equivalence with
[FileViewProof.Accepted](specs/FileViewProof.antt). The statement runs produce
the same body at every budget of at least 256. The first lookahead starts the
source-file node. The EOF transition appends a childless EOF and closes that
root. For any raw token vector the first selection initializes the parser,
and the consumed EOF has the final token’s kind, start, end and clean code.
The offset field of a clean token is unused. The statement count plus the first
token’s starting byte is at most the source length. The checked layout uniquely
decodes the whole view. Conversely, forgetting the view yields an accepting
grammar derivation and a valid tree. Looking one token past EOF failed the
forward proof. Requiring only the initial parser to have no pending error
failed the reverse proof.

[StatementRoots](specs/File.antt) partitions the returned node array
before the EOF and source file nodes. Starting at zero, each statement
occupies a nonempty interval ending in a statement node whose `first`
is the start of that interval. The next interval starts immediately
after that root. The empty file uses zero intervals. The
[induction on the file prefix](proofs/Lib.antt) uses preservation of
earlier nodes through the remaining statements and final two appends.
Both `parse` and `parse_checked` guarantee this on success. Changing
`first` to the exclusive end broke the induction step.

The `interpreted` postcondition of `parse` is an equivalence with
[FileViewProof.Raw](specs/FileViewProof.antt). Each statement owns a
recursive forest of children. The sequence of statements and a childless
EOF belong to a single file root. Every row has a child layout. The
forward direction obtains the layout from the grammar induction before
any check. The converse reconstructs the parser run at every budget of
at least 256. Changing the root end to the EOF start broke assembly.
Both EOF positions now equal the source length in the raw result. The
cursor proof begins at byte zero, preserves the source and establishes
those equalities at the final lookahead. It also gives the raw result
the same initial selection, EOF agreement and statement count bound as
the checked result. The checked proof adds span bounds for every node
and the binary child rules.

[Verdict](specs/File.antt) distinguishes the public outcomes of
`parse_checked`. Success requires a complete file derivation ending at
EOF with no pending diagnostic, the returned nodes, the statement
partition and a successful structural check. On failure, a raw parser
refusal either returns a pending diagnostic from a file run or exhibits
a failed derivation with no earlier diagnostic taking precedence. A structural
refusal requires a complete raw parse and evidence that the structural
predicate fails on those same nodes. Its code is zero and its offset
is the source length. Changing that code to 1128 in the specification
broke the public result proof. The theorem still permits structural
refusal. It does not show that the parser can never construct an
invalid tree.

[VerdictProof.Correct](specs/VerdictProof.antt) characterizes both outcomes
of the actual checked parser directly in terms of the raw grammar and the
structural predicate. For any proposed node array, the checked result is
that array exactly when the raw grammar returns it and it passes the
check. For any proposed error, the checked result is that error exactly
when the raw grammar reports it or the grammar returns a structurally
invalid tree and the error is the internal diagnostic. The two explanations
are disjoint by raw uniqueness. Changing the internal code in this
characterization from 0 to 1128 broke both directions.

The `refusal` postcondition of `parse_checked` is an equivalence with
[FileFailure.Reason](specs/FileFailure.antt). An ordinary grammar error must
persist with the same diagnostic at every budget of at least 256. It
excludes a successful program tree at every budget. The proof lifts the
candidate tree and the refusal to a common limit. A failure of the final
check requires a stable program tree that violates `Well`. A depth error
requires a matching raw refusal
at 256 and excludes every ordinary raw result at any limit through 256.
Extending that exclusion to 257 failed verification.

[TokenizedFile.ForTokens](specs/TokenizedFile.antt) connects the two public
stages. Apply the `pipeline` postcondition of `parse_checked` to the vector
and raw derivation supplied by `tokenize`. The resulting contract proves
uniqueness of that vector and characterizes both checked outcomes. The
file grammar here initializes the parser with `Select` on the vector.
The converse reconstructs the parser’s initial lookahead from that selection
and the raw scan alone. It requires no existing parser derivation.
Requiring the line flag to be false at the selected token broke the proof.
Subsequent steps use the source and contextual tokens, including arbitrary
restarts. The runtime still scans on demand.

[FileDriver](specs/FileDriver.antt) constructs a grammatical result at a
chosen budget given the initial lookahead and an evaluator for statements
at reachable file positions. Its loop recurses on the remaining byte
bound. A non-advancing statement reports the issue at its final token.
Changing that to its initial token failed verification. The driver
constructs the final scan, EOF and file nodes and resolves pending errors.
At budget zero, `base` needs only the initial lookahead. `exhausted`
constructs a statement failure and rules out all child obligations.
[StatementInduction.file](specs/StatementInduction.antt) supplies the
general evaluator from the depth and scanner invariants.

[SelectDriver](specs/SelectDriver.antt) constructs the next significant
token for every raw window through EOF. It decides whether a block comment
contains a line break by induction over its byte interval. The `first`
postcondition on [tokenize](src/lexer.rt) now produces the initial
lookahead, proves its uniqueness and gives the exact budget-zero answer
in both dialects.

[ScanDriver](specs/ScanDriver.antt) constructs a unique raw token at every
offset of every input, including EOF and offsets past it. Its safety theorem
bounds the token kind by 166 and rules out the parser’s depth error 2321.
[RawDriver](specs/RawDriver.antt) now constructs the token list and a
unique lookahead at every restart without an evaluator assumption. Both
use the same relations as the Rattle function contracts. The construction
includes [UTF-8](specs/DecodeDriver.antt) with malformed input, [maximal
byte runs](specs/Runs.antt), [whitespace](specs/SpaceDriver.antt),
[comments and conflict markers](specs/CommentDriver.antt). Counting
one byte for every whitespace character or omitting the slash of the
closing comment delimiter failed verification.

The [symbol construction](specs/SymbolDriver.antt) bounds every
punctuator and line break by the available source bytes.
[HexDriver](specs/HexDriver.antt) finds the first overflow digit even
after the accumulator stops changing. It supports both [identifier
escapes](specs/EscapeDriver.antt) and [quoted escapes](specs/QuoteEscape.antt).
[QuoteDriver](specs/QuoteDriver.antt) constructs the unique string or
template scan at any offset in either tagging mode. Every such scan
excludes the depth diagnostic. Exchanging the EOF diagnostics for
strings and templates failed verification, as did reporting an unexpected
character instead of EOF inside an unfinished identifier escape.

The [keyword generator](generate.mjs) constructs a decision for each
of the 84 spellings. The identifier fallback needs an exclusion for every
one. [LetterDriver](specs/LetterDriver.antt) decides Unicode table
membership and constructs identifier runs with their earliest escape issue.
It also proves that the JSX and regular expression suffix scans have
unique endpoints. [WordDriver](specs/WordDriver.antt) assembles the bytes
used for keyword lookup. Always retaining all text between escapes failed
the braced escape proof. [NameDriver](specs/NameDriver.antt) constructs the
unique name token at any in-range start, including private names and the
invalid-character fallback.

The [digit](specs/DigitDriver.antt) and [decimal](specs/DecimalDriver.antt)
constructions track the first separator or exponent error. Moving the
repeated separator offset one byte earlier failed verification.
[NumericTail](specs/NumericTail.antt) uses the name and escape results to
decide the identifier and single-unit suffix cases. [NumberDriver](specs/NumberDriver.antt)
constructs the unique numeric result for any in-range start and proves
the extra radix and legacy constraints used by the scanner. Exchanging
the token kinds for ordinary numbers and BigInts failed verification.

The public [Rattle tokenizer](src/lexer.rt) has a `computed`
postcondition equating the complete vector to the first component of
`RawDriver.tokenize source.now`. The [implementation proof](proofs/Lib.antt)
uses uniqueness of the token trail. Substituting an empty input for
the caller’s bytes in the equation broke this proof.

[MovementDriver](specs/MovementDriver.antt) constructs the unique
reset, advance and emission results for any parser state and computes
arbitrary lookahead. Using the literal start for the adjusted octal
diagnostic after a minus failed verification.

[DepthRoom](specs/DepthRoom.antt) defines a sufficient budget of
seven plus eight times the source byte length. It proves that descending
one level spends one unit, and that consuming at least one byte allows
one descent and any new phase from zero through seven. Replacing strict
progress with a nondecreasing position failed verification. The local
lemmas also separate pending scanner errors from depth exhaustion.
The statement induction discharges the recursive calls below.

[SettledDriver](specs/SettledDriver.antt) constructs a stable raw file
answer at that budget or higher, given an ordinary statement evaluator
for inputs satisfying the depth and scanner invariants. It uses statement
determinism to recover these invariants after every file prefix and
accounts for pending scanner errors when reporting the result.

[CheckDriver](specs/CheckDriver.antt) decides the nested span and
binary-child specification by structural recursion over the tree.
Every raw derivation therefore gives a checked answer. With the same
statement premise, the checked answer is ordinary and unique across
all sufficient budgets. Assigning byte zero instead of the source length
to structural failure broke the proof.

[StatementDriver](specs/StatementDriver.antt) constructs ordinary raw
and checked file answers without a statement evaluator for one fragment.
At every scanner restart offset, the next significant token must be
EOF, a brace, a semicolon or a token other than a comma in
[Invalid](specs/StatementEntry.antt). The comma is excluded because a type
argument probe can reread it as an opening angle.
This condition applies even inside trivia. The proof covers unbalanced
braces and arbitrary nesting. Each descent into a block decreases the
remaining depth. Within a block, each successful iteration advances the
next token or reports an error. Using the previous token for that error
broke the [block proof](specs/BlockDriver.antt). Adding identifiers to
the fragment also failed verification. For general inputs, the statement
induction also constructs runs for the other statement starts.

[PredictionDriver](specs/PredictionDriver.antt) constructs the variable,
declaration and misplaced-statement decisions from any parser record.
The loop over modifiers decreases a bound on the unscanned bytes whenever
the next token is not EOF. Ignoring the line break after a restricted
modifier broke the proof. [Routes](specs/Routes.antt) selects the next
production, including the distinction between static and dynamic import
and between `const enum` and variable declarations.
[DispatchDriver](specs/DispatchDriver.antt) constructs the statement run
given a run for that production with its state and root guarantees.
Assigning the try-statement root to switch failed verification.
[BodyDriver](specs/BodyDriver.antt) lists the inputs to each branch.

[TerminalDriver](specs/TerminalDriver.antt) constructs terminal results,
including implicit semicolons, member separators, split angle brackets and
the distinct identifier rules. Using the EOF token start instead of the
previous end for a missing identifier name broke verification.
[JumpDriver](specs/JumpDriver.antt) constructs jump statements. Only
`throw` and `return` can require an expression evaluator. Moving the
missing operand of `throw` across a line break to the next token failed
verification. Variable statements require a variable list result.
Their semicolon handling and final root follow from that result.

[SequenceDriver](specs/SequenceDriver.antt) constructs comma sequences
using smaller assignment-expression calls. [GroupDriver](specs/GroupDriver.antt)
proves that a successful condition advances the byte cursor. Dropping
restoration of the enclosing `in` context broke the grouped expression
proof. [EvaluationDriver](specs/EvaluationDriver.antt) constructs expression
statements, labels and required bodies. Its recursive calls for assignments,
statements and required bodies have strictly smaller cost. The statement
premise includes EOF, which can occur after a condition or label. Moving
the fallback name diagnostic to the previous token end failed verification.

[StatementInduction](specs/StatementInduction.antt) constructs ordinary
statements and required bodies together by induction on the remaining
depth and call rank. The [control rules](specs/FlowDriver.antt) cover
`if`, `with`, `while` and `do`, including optional `else` and a trailing
semicolon. Replacing that semicolon with a comma or taking two induction
steps at once failed verification.

[HandlerDriver](specs/HandlerDriver.antt) constructs `try`, `catch` and
`finally` using smaller calls for statements and a variable binding.
Changing the missing-handler code from 1472 to 1005 failed verification.

[VariableListDriver](specs/VariableListDriver.antt) constructs lists in
ordinary statements and loop headers. It decides when a binding is omitted
before `of` and restores the outer context on success. Allowing `in`
while reading a loop binding failed verification.

[LoopBoundary](specs/LoopBoundary.antt) constructs the initializer and
handles the closing parenthesis and body. [LoopDriver](specs/LoopDriver.antt)
constructs the classic header, `for in`, `for of` and `for await of`.
Retaining the outer context in the initializer or using the `for of`
root for `for in` broke verification.

[SwitchDriver](specs/SwitchDriver.antt) constructs the discriminant,
case block and clauses with separate decreasing bounds for the clauses
and the statements within each clause. Substituting a case node for
a default clause failed verification.

For import and export syntax, [SpecifierDriver](specs/SpecifierDriver.antt)
resolves `type` through up to three lookahead tokens and evaluates the
comma-separated list. [EntityDriver](specs/EntityDriver.antt) constructs
qualified names and their diagnostics in strict and permissive modes.
[BindingsDriver](specs/BindingsDriver.antt) supplies the `defer` and
`type` tests, import clauses, named exports and namespace reexports.
All three use the cursor and pending diagnostic invariants alone. Changing
the import node to an export node, the offset on a private name after a
dot, or the string test in `defer from` failed verification.

[AttributeDriver](specs/AttributeDriver.antt) constructs the list of
import attributes and the enclosing options for import types.
[SourceDriver](specs/SourceDriver.antt) covers module specifiers, sources
and the two forms of import alias. [ImportDriver](specs/ImportDriver.antt)
constructs a full static import, including its root and span, given
the smaller assignment-expression evaluations. AnTT rejected using
`=` in place of the options colon, starting the external reference at
the argument, and treating `type` as the deferred phase.

[ExportDriver](specs/ExportDriver.antt) constructs assignments,
namespace exports, lists and reexports under the assignment hypothesis.
It proves that success restores the enclosing async context. AnTT rejected
leaving the context enabled.

[ModifierPrediction](specs/ModifierPrediction.antt) decides the
declaration and member cases, including `export default`, `const enum`
and static blocks. [DecoratorDriver](specs/DecoratorDriver.antt) derives
the depth bound for the decorated chain from consumption of `@`.
[ModifierDriver](specs/ModifierDriver.antt) uses smaller chain evaluations
to construct the modifier list and the four flags used by declarations.
Changing the line-break test, parsing a decorator in ordinary chain mode,
or advancing to phase three after the first modifier and decorator
failed verification.

[PropertyDriver](specs/PropertyDriver.antt) obtains the required
expression budget after consuming `[` or `=`.
[EnumDriver](specs/EnumDriver.antt) uses these results to construct
members and initializers, including the separator checks and restoration
of the enclosing flags. Changing the closing bracket to a parenthesis
or keeping the enum context failed verification.

[NamespaceBlock](specs/NamespaceBlock.antt) reuses the ordinary block
derivation and its statement prefix. It proves the frame before the
final node and replaces the block action with a module block and a
module declaration. [NamespaceDriver](specs/NamespaceDriver.antt)
evaluates dotted names by induction on a bound on the remaining bytes.
Its only input beyond the starting state and keyword is an evaluator
for smaller statement calls. AnTT rejected the ordinary block kind and
a recursive call using the unchanged bound.

[DeclarationCases](specs/DeclarationCases.antt) composes the modifier
scan with imports, exports, namespaces, enums, variables and missing
declaration errors. [DeclarationDriver](specs/DeclarationDriver.antt)
selects all branches, including functions, classes and type declarations.
A statement at rank zero pays one depth unit before calling a declaration
at rank 13. The cost decreases because each depth unit counts for 14.
Starting the import after its modifiers or using rank 14 failed verification.

[BindingElementDriver](specs/BindingElementDriver.antt) constructs
shorthand, renamed, omitted and initialized entries.
[BindingDriver](specs/BindingDriver.antt) derives nested binding targets
by induction on the call cost. It handles entries within a pattern by
a separate induction on the remaining input. Moving an omitted entry
to the comma or exchanging the pattern roots failed verification.

[TypeDriver](specs/TypeDriver.antt) turns smaller type expressions into
scoped type entries, annotations and alias values.
[VariableDriver](specs/VariableDriver.antt) constructs a declaration from
a target, optional definite assignment marker, annotation and initializer.
AnTT rejected resetting the generator flag on return from a type and
using a question mark in place of an exclamation mark.

[ReturnDriver](specs/ReturnDriver.antt) constructs ordinary return
annotations, type predicates and assertion signatures, including the
`this` subject. [ParameterDriver](specs/ParameterDriver.antt) evaluates
receivers and rest or ordinary parameters from the modifier, binding,
annotation and initializer results.
[ParameterListDriver](specs/ParameterListDriver.antt) constructs the
parenthesized and bracketed lists and index signatures. Using an
identifier leaf for `asserts this`, moving the modified receiver error
past the modifiers or swapping the closing delimiters broke verification.

[GenericHeadDriver](specs/GenericHeadDriver.antt) constructs the generic
parameter name or diagnostic after modifiers.
[ArgumentPrediction](specs/ArgumentPrediction.antt) proves that the
lookahead through opening parentheses terminates, then decides the type
argument and expression constraint tests.
[TypeArgumentDriver](specs/TypeArgumentDriver.antt) uses smaller type
entries to evaluate the list including split `<<`, trailing commas
and failures. Changing error 1139 to 1005 or dropping negative bigint
literals from the prediction failed verification.

[ConstraintDriver](specs/ConstraintDriver.antt) constructs the value
of an expression constraint from smaller unary and binary runs.
[DefaultDriver](specs/DefaultDriver.antt) restores the destination tree,
parses the optional default, and relocates the saved value using
`CopyDriver`. It also handles ordinary type constraints.
[GenericDriver](specs/GenericDriver.antt) combines these results for a
whole list in either conditional type mode. It proves that an absent
opening angle leaves the parser unchanged. Lowering the exponentiation
threshold or emitting a type reference for a type parameter failed
verification.

[MethodDriver](specs/MethodDriver.antt) constructs the method header,
switches the async and generator contexts for the parameters, annotation
and body, and restores the outer context on success. It handles missing
bodies and automatic semicolon insertion.
[FunctionDriver](specs/FunctionDriver.antt) uses that construction for
declarations and expressions, including generators and anonymous default
exports. Ignoring the export context during annotation failed verification.

[BinaryDriver](specs/BinaryDriver.antt) constructs binary runs from
unary and type evaluation. Each eligible operator, including a rescanned
greater-than operator, has positive width. The right operand and the
type after `as` or `satisfies` preserve the resulting advance. This
proves strict progress of each successful iteration. A second induction
handles recursion on the right operand. Using the same precedence
threshold for all right operands failed verification.

[UnaryStartDriver](specs/UnaryStartDriver.antt) decides contextual
`await`, distinguishes JSX starts from type assertions and handles the
postfix line break rule. [UnaryDriver](specs/UnaryDriver.antt) constructs
prefix, update and assertion runs by induction, including the power
operator restriction. Swapping the invalid tag diagnostic from 1109 to
1003 or the assertion diagnostic from 17007 to 17006 broke verification.

[ArrowPrediction](specs/ArrowPrediction.antt) decides whether an arrow
signature is definite, including the TSX generic lookahead.
[ArrowProbeDriver](specs/ArrowProbeDriver.antt) evaluates the signature
and proves exact restoration on decline and strict byte progress on a
committed arrow. The ordinary error case includes rejected definite
signatures and missing arrows. Looking one token too early after `const`
or accepting `=` in place of `=>` broke verification.

[ArrowBodyDriver](specs/ArrowBodyDriver.antt) uses the committed arrow's
advance for expression and block bodies.
[AssignmentTailDriver](specs/AssignmentTailDriver.antt) covers target
rejection, assignments and both conditional branches after the infix run.
[ExpressionDriver](specs/ExpressionDriver.antt) constructs the recursive
assignment result including `yield` and `yield*`. Treating the arrow body
as a generator, suppressing `in` in the true branch or wrapping a yield as
an await broke verification.

[JsxStringDriver](specs/JsxStringDriver.antt) constructs attribute
strings and proves that replacing a scanned token preserves the cursor
invariants after emission. [JsxIdentifierDriver](specs/JsxIdentifierDriver.antt)
handles extended spellings, escapes and `this`.
[JsxNameDriver](specs/JsxNameDriver.antt) uses those results for simple,
namespaced and dotted names. Excluding the closing quote, using a start
character test for a continuation or replacing a namespaced name with a
property access broke verification.

[JsxExpressionDriver](specs/JsxExpressionDriver.antt) constructs empty,
spread and populated expression containers from smaller assignment runs.
[JsxAttributeDriver](specs/JsxAttributeDriver.antt) covers bare attributes
and all three value forms, using smaller JSX calls for nested elements.
It handles both token progress and the stalled-list error. Emitting
an ordinary expression for a spread or reporting 1005 in place of
1145 for an invalid value failed verification.

[JsxTextDriver](specs/JsxTextDriver.antt) constructs text spans, including
the whitespace scan and the priority of a conflict marker over a later
error. [JsxChildDriver](specs/JsxChildDriver.antt) combines text, containers
and nested elements. Each iteration advances the byte cursor or terminates
with a closing delimiter or an error. Replacing the stray-brace diagnostic
with 1382 or returning 1128 at EOF instead of the missing-tag error broke
verification.

[JsxHeadDriver](specs/JsxHeadDriver.antt) constructs the opening tag,
including type arguments and self-closing tags. [JsxClosingDriver](specs/JsxClosingDriver.antt)
compares node kinds and identifier spelling over bounded ranges.
[JsxElementDriver](specs/JsxElementDriver.antt) derives element evaluation
from assignments and type entries below the same bound. Its induction
supplies smaller element calls for both attributes and children. The
expression induction can now supply JSX when evaluating a unary expression.
Changing a mismatched name diagnostic to 17015, closing a fragment as
an element or using an ordinary element for a self-closing tag each
failed verification.

[HeritageBaseDriver](specs/HeritageBaseDriver.antt) decides contextual
base starts and handles chains with existing or additional type arguments.
[HeritageDriver](specs/HeritageDriver.antt) handles the nested lists of
clauses and bases. Each loop uses its own token-start progress test.
Reversing the import lookahead after `implements` or returning 1005
instead of 1109 for an invalid follower after a comma failed verification.

[MemberPrediction](specs/MemberPrediction.antt) constructs class and
type member lookahead with a shared scan over modifiers. Each step reads
a later token, and the two modes have different stopping conditions.
[MemberKeyDriver](specs/MemberKeyDriver.antt) decides index signatures
and accessor names, including the case where the default already equals
the accessor kind. Reversing the class modifier test or dropping `]`
after an optional index name failed verification.

[FieldDriver](specs/FieldDriver.antt) constructs field annotations,
initializers and terminators. [MemberDriver](specs/MemberDriver.antt)
combines those fields with index signatures, constructors, accessors,
methods and static blocks. [ClassDriver](specs/ClassDriver.antt)
constructs declarations and expressions, including generic headers,
heritage and the member loop. Enabling async context in a field initializer,
disabling it in a static block or omitting the exported-class context
during heritage parsing each broke verification.

[RegexDriver](specs/RegexDriver.antt) constructs the rescan for a slash
in expression position. [TemplateTokenDriver](specs/TemplateTokenDriver.antt)
handles retries for tagged templates and rescans at a closing brace.
[TemplateLoopDriver](specs/TemplateLoopDriver.antt) measures the remaining
source at each substitution. [TemplateDriver](specs/TemplateDriver.antt)
supplies an expression sequence or a type entry and restores the surrounding
context. Reversing the initial cursor inequality failed verification.

[ObjectDriver](specs/ObjectDriver.antt) constructs spread properties, fields,
shorthand assignments, methods and accessors. [ItemsDriver](specs/ItemsDriver.antt)
uses that proof for objects and proves when a comma can denote an omitted
array element. Changing the Rattle implementation to emit a spread node
instead failed the tree proof. [ProbeDriver](specs/ProbeDriver.antt)
proves rollback on a rejected type argument trial under the depth bound.
[TailDriver](specs/TailDriver.antt) and [SuffixDriver](specs/SuffixDriver.antt)
use this result to separate a growing suffix, a stop and an error.

[PrimaryDriver](specs/PrimaryDriver.antt) handles the starting token,
including contextual names, nested constructors and class expressions.
[ChainDriver](specs/ChainDriver.antt) combines the starting tree with
successive suffixes. A continuing step must advance the token start.
A successful ordinary stop restores the parser at the start of that
suffix. Induction on the remaining depth and call rank supplies the
recursive chain calls inside constructors, decorators and arguments.

[SignatureModifierDriver](specs/SignatureModifierDriver.antt) constructs
modifier sequences and proves that lookahead preserves the node list.
[TypeSignatureDriver](specs/TypeSignatureDriver.antt) and
[TypeMemberDriver](specs/TypeMemberDriver.antt) construct call, construct,
index, accessor, method and property signatures. [TypeBodyDriver](specs/TypeBodyDriver.antt)
checks progress at each member and requires a closing brace even at EOF.
[TypeDeclarationDriver](specs/TypeDeclarationDriver.antt) handles interfaces
and type aliases, including the line-break restriction after `type`.
Reversing the alias line-break test in Rattle broke both the diagnostic
and the name derivation.

[TypeExpressionDriver](specs/TypeExpressionDriver.antt) combines callable,
union and conditional type evaluation. Each recursive call uses a smaller
cost. [OperandDriver](specs/OperandDriver.antt) descends under type
operators, handles conditional `infer` rollback and iterates postfix
operators with a strict cursor bound. Reversing the rollback condition in
Rattle failed two proofs, including construction of the constraint rule.
For [tuples](specs/TupleDriver.antt), changing an optional element to
a rest element in the Rattle update broke the derivation even though
both are tuple nodes. [Mapped types](specs/MappedDriver.antt) cover
key remapping and modifier errors. [JSDoc functions](specs/DocFunctionDriver.antt)
cover receiver parameters, module paths and optional or variadic values.
The tuple and parameter loops each recurse on the remaining source
length after a strict increase in the token start.

[BaseDriver](specs/BaseDriver.antt) selects among these forms,
[named types](specs/NamedDriver.antt), literals, grouped and rescanned
types, template types and invalid starts. A leading `!` consumes input
and descends at a smaller cost. [TypeExpressionDriver](specs/TypeExpressionDriver.antt)
uses the resulting base evaluator inside the type induction.

This closes the statement induction. For every byte sequence and either
dialect, `settled` constructs raw and checked answers at every sufficient
budget. Neither answer is a depth error. Both are unique among ordinary
answers at arbitrary finite budgets and persist at all larger budgets.
There is no premise requiring an existing derivation, a successful scan,
a particular token or an evaluator for another production.

The reference [tokenizer theorem](../../lean/Proofs/Lexical/LineLoop.lean)
requires agreement with the lexical specification, including lexical errors.
The [checked parser theorem](../../lean/Proofs/CheckedFile.lean)
requires a stable grammar outcome and agreement on the interpreted tree.
An ordinary syntax refusal needs a grammar or check reason. Resource failures
have distinct conditions. Exact first parser diagnostic codes and offsets
are an additional comparison against TypeScript here.

## Optimized runs

[bench.mjs](bench.mjs) checks the ordered manifest of path, bytes, raw token
count and node count on every run. The same 353 original files total 4,545,128
bytes, 341,524 tokens and 268,070 nodes. Both sides load the files before
timing. Each of six rounds alternates which implementation goes first. Discard
the first of eight repetitions per stage, take the best of seven, then the
median of the six round results. Times below are milliseconds for the whole
corpus on one logical CPU of a shared AMD Ryzen 5 3600.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8.652 | 22.134 | 1.182 | 23.276 | 39.274 | 285.462 |
| 2 | 8.658 | 22.171 | 1.187 | 23.340 | 38.841 | 278.079 |

The two runs above used the binaries of `d76267a98`. The verified binaries
of `34ddce7dd` ran twice on the same host on 2026-12-24.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8.636 | 22.150 | 1.178 | 23.144 | 40.878 | 228.151 |
| 2 | 8.641 | 22.242 | 1.188 | 23.200 | 41.273 | 231.425 |

Two more runs on 2026-12-26 used the verified tree of `fabe9cdb9` on
the same host and inputs. These timings exclude the tree dumper. Rattle
builds flat rows and TypeScript builds compiler objects.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8.734 | 21.920 | 1.182 | 23.078 | 38.727 | 296.778 |
| 2 | 8.601 | 21.755 | 1.178 | 22.926 | 39.542 | 292.703 |

On 2026-12-30 the verified binaries of `59ed17035` ran on the same
inputs with Node 18.19.1 and TypeScript 5.9.3. Both runs used
`taskset -c 9 make bench` in this directory on a busy shared host.
The benchmark binary had SHA-256
`dfaa710b3d8eb12eef478af337409988652a98bb3b30dec18ac1d49c56d32b41`.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 5.741 | 14.250 | 1.592 | 14.616 | 56.113 | 475.471 |
| 2 | 5.766 | 13.789 | 1.538 | 14.221 | 51.943 | 424.906 |

The named type proofs at `5d26a1a44` produced the same benchmark binary
and used the same inputs and commands on 2026-12-30. The changes in
timing between runs include host load.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4.205 | 10.266 | 1.236 | 11.357 | 38.717 | 301.097 |
| 2 | 4.254 | 10.272 | 1.234 | 11.330 | 38.864 | 281.220 |

The object type proofs at `03dc35af6` produced the same optimized
binaries. Two more six-round runs on the same 353 files on 2026-12-30
gave these medians in milliseconds.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4.314 | 10.385 | 1.263 | 11.491 | 39.182 | 296.965 |
| 2 | 4.262 | 10.344 | 1.266 | 11.433 | 39.434 | 299.380 |

The declaration proofs at `76a8ef3c6` also left the binaries unchanged.
Two runs of the same benchmark on 2026-12-30 gave these medians in
milliseconds on the shared host.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 5.552 | 13.330 | 1.433 | 14.251 | 42.135 | 411.827 |
| 2 | 5.500 | 12.906 | 1.432 | 14.388 | 47.265 | 400.110 |

The tuple and atomic type proofs at `4ea8591b5` left all three optimized
binaries unchanged. Two six-round runs on the same 353 files on
2026-12-31 gave these medians in milliseconds.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4.624 | 11.316 | 1.351 | 12.140 | 42.186 | 373.822 |
| 2 | 4.524 | 10.881 | 1.306 | 11.948 | 41.177 | 320.838 |

The operand proofs at `33bc47076` produced the same binaries. On
2026-12-31 the two runs on those 353 files gave the following medians
in milliseconds. The shared host ran both parsers more slowly in the
second run.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4.442 | 10.698 | 1.287 | 12.468 | 42.485 | 421.087 |
| 2 | 4.503 | 14.839 | 1.283 | 17.313 | 56.605 | 525.811 |

The union and intersection proofs at `9fdc38540` also left the binaries
unchanged. Two six-round runs over the same files on 2026-12-31 gave
these medians in milliseconds.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4.231 | 10.318 | 1.251 | 11.361 | 39.290 | 313.777 |
| 2 | 4.300 | 10.303 | 1.261 | 11.388 | 38.713 | 305.235 |

After removing the grammar fallback and checking every type expression
return at `328128774`, the optimized scanner, tree dumper and benchmark
still matched the preceding binaries byte for byte. The two six-round
runs on 2026-12-31 used the same 353 files and gave these medians in
milliseconds.

| Run | Rattle scan | Parse | Check | Checked parse | TypeScript scan | createSourceFile |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4.219 | 10.270 | 1.231 | 11.350 | 39.119 | 285.010 |
| 2 | 4.216 | 10.281 | 1.232 | 11.349 | 38.865 | 271.985 |

All eight builds passed 127 unit tests. Both dumpers agreed on 32,221
fixtures, 706 corpus cases and 330 deletion cases. All 53 supplemental
scanner groups matched. Class fields and nested JSX differed in their
first diagnostics. The two `await` mismatches were accepted files whose
compiler trees repeated an export. To reproduce the differences, run the
following from this directory after building the binaries.

```sh
node oracle.mjs tree field-recovery ../bazel-bin/typescript/tree
node oracle.mjs tree await-recovery ../bazel-bin/typescript/tree
node oracle.mjs tree jsx-outer-recovery ../bazel-bin/typescript/tree
```

The three groups matched 26 of 34, 2 of 4 and 0 of 8 cases respectively.
These comparisons and the timings do not establish grammar completeness.

For `d76267a98` the first run varied from 270.538 to 304.539 ms for
TypeScript and 22.892 to 23.424 ms for Rattle checked parsing. Both
runs used the same three optimized binaries on the shared host.
The SHA-256 digests below identify the binaries.

| Binary | SHA-256 |
| --- | --- |
| tokens | `73dfa52647d82f44b2e5b9d5d33bb00bd6eb65e67b6819d9296cd6f15d17b4fd` |
| tree | `929ba94bc81a15ece68c2e2471c3ae4a864c58474ea6856e1204638dc3592e45` |
| bench | `3a3007717c50d45f65c06cc16792bf50586732fe63c7c29566c39d501dfcdc32` |

Parse and checked parse each include scanning. Check reuses built trees.
The stage measurements are independent. Timing excludes dumps and the
diagnostic comparison. Rattle materializes the raw token vector while the
TypeScript scanner is consumed for a count. The native parser stores four
integers per node and stops at the first error. The compiler constructs richer
objects and supports recovery. The timing advantage applies to this workload
and representation.

The node projection omits field roles, decoded values, flags and attached
JSDoc. Type checking, binding, subsequent diagnostics and recovery trees are
outside the comparison. Raw scanner comparisons and the first diagnostic
can agree even when recovery stops at different bytes. For example, on
`/abc);` the compiler's `reScanSlashToken()` ends at byte 4. The
[regex parser](src/parser/context.rt) resets at byte 6. Both report
1161 at byte 0.

The recursion budget is 256 guarded entries. A concrete
difference is 500 unary `!` operators followed by `x` and a newline. TypeScript
accepts that file and this parser reports 2321 at byte 253.

The [depth tests](src/parser.rt) also cover speculative parsing. With
252 repetitions of `keyof` followed by a newline between `f<` and
`A>(x);`, the result is one call. With 253, the verified binary at
`4c85080e` silently produced 254 statements. It now reports 2321 at byte 1520.
TypeScript accepts both inputs as one call. For an ambiguous arrow
signature and a destructured function type, the tests similarly check
the last successful depth and the next step. The earlier binary reported
1005 at bytes 5 and 13 respectively. At `01527b03` the diagnostics are
2321 at bytes 1531 and 266 respectively. For malformed union and
intersection constituents the same boundary separates 1385 or 1387 from
2321. These resource tests are separate from the comparison table.

The depth tests also put the invalid literal `01` at that boundary, using
`keyof ` with a space as the repeated prefix. The generic call and the arrow
signature both report 1121 when there is room left. With one extra prefix
the earlier verified binary returned 1005 at byte 8 or 5 after discarding
the speculative result. The tests now require 2321 at byte 1520 or 1531.
TypeScript reports 1121 at the literal in all four cases.

The pending-error regression uses `f<readonly readonly 01 | `, then
252 or 253 copies of `keyof `, then `A>+x;`. It repeats with `&` in place
of `|` in both dialects. TypeScript reports 1005 at byte 11 in all eight
cases. At 252 the speculative parse rolls back and agrees. At 253 the
earlier optimized binary reported 1121 at byte 20 from the unfinished
probe. The parser now reports its resource failure 2321 at byte 1543.
Changing the priority test to 2322 broke the AnTT proofs.

The depth limit does not bound total work linearly. For example, nesting
`infer X extends (…) ? T : T` around `A` in a type alias can double the
work at each level. The parser discards the tentative constraint when it
sees the question mark and then parses it again as a conditional bound.

The label proof uses the current generator and async flags. The parser
does not yet revisit earlier statements in a file later identified as a
module. For example, it accepts `break await; export {};`, where TypeScript
reports 1003 at byte 6.

In separate probes at `4c85080e`, three previously reported differences
now match. The parser accepts `declare namespace\n{}` with a newline before
the brace. It reports 1128 at byte 0 for `export type;` and 1146 at byte 12
for `class C { @d<T> [k]() {} }`.

The TSX arrow guard requires a contextual identifier or `const` after
`<`. After the optional `const` and one token it accepts a comma, an
equals sign or `extends` unless followed by `=`, `>` or `/`. This fixes
`const f = <const T>(x:T)=>x;` in a separate smoke test, with 17008 at
byte 11. Two other probes still disagree after choosing JSX. For
`function* f() { const g = <yield,>(x:T)=>x; }` and
`async function f() { const g = <await,>(x:T)=>x; }` the compiler
reports 17008 at the tag name, while the parser reports 1003 at the
comma. These probes are outside the comparison table.

For a missing closing angle before a JSX attribute name, the parser
can report 17008 at the tag name if a name followed by `>` remains and
there is no later `<`. [JsxTokens.OpenEnd](specs/JsxTokens.antt) also
covers missing type arguments such as `<A<,>>`. Those cases account
for four additional matches in the generic recovery suite. The main
suite includes 20 variations of omitted arguments and 37 controls for
the difference between a closing slash, division and block comments.

These nine probes first disagreed at `c3d64a1c`. Eight now match in
the main suite. The tagged template still differs. The table preserves
the earlier results, with the first diagnostic code and zero-based byte
offset. The newline and U+FFFD below denote actual source characters.

| Input | TypeScript 5.9.3 | Parser at `c3d64a1c` |
| --- | --- | --- |
| `x = super<T>();` | 2754 at 9 | Accepted |
| `x = super<1;` | 1034 at 9 | Accepted |
| `x = a?.b.#x;` | 18030 at 9 | Accepted |
| `x = a.\nlet y;` | 1003 at 6 | 1005 at 11 |
| `x = <A/><B/>;` in TSX | 2657 at 4 | 1109 at 11 |
| `const x = <A x=<B/><C/>/>;` in TSX | 2657 at 15 | 1003 at 19 |
| `x = +<1/>;` in TSX | 1003 at 6 | 1109 at 5 |
| ``tag`ok` @`` | 1443 at 3 | 1005 at 8 |
| U+FFFD followed by `x` | 1490 at 0 | 1127 at 0 |
