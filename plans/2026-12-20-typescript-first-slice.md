# First verified TypeScript and TSX slice

These results describe `d01024d5`, the implementation of batches 4–6 in the
[grammar plan](2026-12-19-full-typescript-grammar.md). The closed grammar has 32
parser alternatives. The tests exercise 61 alternative and dialect pairs through
EOF. There are 23 accepting files, 12 parser refusals, 5 later check fixtures and
3 diagnostic suppression probes. The full language still needs the later batches.

## Guarantees and limits

The independent specification uses byte lists, a typed grammar evaluator and a
source-order tree. Its fuel of ten times the number of byte boundaries suffices
for this grammar. `parse_outcome` shows that a smaller budget either gives the
same result or exhausts. The translation uses a fixed budget of 64. Each rule
spends one unit and siblings reuse their parent's remaining budget.

- `parse_file_correct` and `parse_checked_correct` assume a machine word wider
  than 32 bits, `FileRoom` and a non-exhausted evaluation at the Rust depth.
  `FileRoom` bounds all allocated nodes and token slots at the end of the run,
  including those retained after a miss. It is a condition on an execution.
  A sufficient bound from the source length alone remains work for later batches.
- `parse_total` and `parse_checked_total` need only the word-size assumption.
  `TooLarge` requires a witness that the arena has passed the last representable
  ID or the live token count has reached the machine maximum. `Exhausted` requires
  exhaustion in Lean. In the checked theorem the budget is then strictly below
  the proven fuel bound. These proofs use the allocation model of Aeneas.
- `check_correct` assumes the root decodes to the specified tree. A successful
  parse supplies this fact. `check_same_meaning` allows unrelated trace slots,
  different arena layouts and abandoned nodes. `parse_checked_ok_iff` identifies
  the returned Rust tree with the raw parser's tree, including its live trace.
  `checked_trace_rebuilds_source` recovers the original bytes.

In separate Lean sessions, `#print axioms` reported only `propext`, `Classical.choice`
and `Quot.sound` for the scanner, file, limits, totality, checker, checked parser
and trace reconstruction theorems. Python's `parse_checked_correct` and
`tokenize_then_parse_checked_correct` give the same list. Keep the two queries in
separate modules. Both generated libraries declare `instDiscriminantNodeKindIsize`
and Lean rejects the second import in a shared module.

## Mutation tests

Start from an isolated checkout with passing proof builds and `make ts-ast`.
Change one Rust expression, run `make translate-ts` and build the affected proof
module with `lake build --wfail` from `lean/`. Run `make ts-ast ONLY=group/rule__1`
separately. Restore the original Rust source before the next change. Using
`make verify-ts` alone would stop at the changed translation.

| Rust mutation in `src/parser/` | Failing theorem in `Proofs/TypeScript/Parser/` | Failing fixture under `resources/ast/` |
|---|---|---|
| In `atom.rs` scan integers with `Regex` | `PrimaryAtom.lean:72`, `primary_atom_spec` | `basic/primary_expression__1.ts` keeps the same tree but records the wrong goal on bytes 1..2. |
| In `binary.rs` call `chain` for the right operand | `BinaryLoop.lean:37`, `chain_loop_spec` | `binary/multiplicative__1.ts` changes the root slash from 10..11 to 6..7, producing `f(ok) / (x / g)` with the same trace. |
| In `variable.rs` end the declaration at `semi.stop` | `Variable.lean:103`, `parse_variable_statement_spec` | `statement/variable_statement__1.ts` extends the declaration from 14..37 to 14..47, including trailing trivia and the semicolon. |

## How to extend a proof

1. **Guard.** In `Spec/TypeScript/Rules/Expressions.lean`, `arrowTypes` accepts
   a single bare parameter in TS and requires a trailing comma in TSX.
   `arrowHead` attempts the type parameters, parameter list and arrow together.
   In `parser/head.rs` save the trace checkpoint before the attempt. In
   `Proofs/TypeScript/Parser/ArrowHead.lean`, use the type parameter theorem to
   relate the two trailing-comma flags, split on mode and flag, then compose
   the three results with `Post.bind`. Apply `parser_attempt_spec` to rewind a
   miss and propagate resource failures. Commit the body with `.cut` after
   the arrow. Exercise both outcomes with `make ts-ast ONLY=arrow/arrow_function`.
2. **Loop.** In `Parser/File.lean`, relate the accumulated IDs to the list of
   completed statements using `Resolved`. Track trace validity, the original
   offset, the current stop and a bound on the number of IDs by the stop.
   Induct on a counter strictly above the remaining bytes. After a successful
   statement use `run_progress` to decrease it, extend old meanings with `grow`,
   prove the push safe and prepend the trace. A miss finishes the list at the
   old stop. Propagate every other error. See `parse_file_spec` and
   `make ts-ast ONLY=file`.
3. **Recursion.** For each rule in `Parser/Expressions.lean`, first prove a
   step assuming the results for smaller budgets. Split depth zero before
   subtraction. Translate the successful branch to the matching Lean form
   and prove that its new ID has the required meaning. Keep suffix loops on
   their own byte measures. Assemble all 11 fields of `ExpressionGroup` in
   `expression_group` by induction on `depth.val`. Project each rule theorem,
   register its exact statement in `Coverage.lean` and run `make ts-ast`.
4. **Check.** Define the violation, byte comparison and minimum in
   `Spec/TypeScript/Checks.lean`. Register the check in `nodeChecks`. Prove
   source bounds for every name and match the earlier attributes against
   the list prefix in `Proofs/TypeScript/Check/Attributes.lean`. In
   `Check/Correct.lean` induct over traversal events. On entry combine the
   candidate with the previous minimum using associativity. On exit preserve
   the minimum. Rewrite the entry sequence to preorder and apply the result
   to the tree supplied by the file theorem. Compare raw and checked results
   with `make ts-checks`.

## Cost at the first milestone

The 25 Rust source modules have 3,180 lines including inline tests and 2,352
before test sections. Integration tests add 893 lines and the example driver
803. Lean has 2,832 specification lines in 37 files, 7,847 proof lines in 127
files and 4,199 generated lines in two files. Counts include blank lines.
Aeneas produced three mutual blocks in `Funs.lean`.

| Group | Functions including helpers | Lines including delimiters |
|---|---:|---:|
| Types | 7 | 218 |
| Expressions, postfix forms and JSX | 23 | 716 |
| Statements | 2 | 107 |

With Lean 4.36.0, four Lean threads and the pinned Aeneas release,
`make translate-ts` took 8.06 seconds. In an isolated checkout with dependencies
cached and no project `lean/.lake/build`, `make verify-ts` took 194.48 seconds.
Repeating the command took 13.33 seconds. Both runs included fresh translation
and completed 3,943 Lake jobs. These are single wall-clock samples on the same
machine as the stack tests, with other builds running concurrently.

### Stack

Measured on an Apple M1 Max, macOS 27.0.1, Rust 1.96.0, arm64. Compile the library
and a worker directly with `rustc --edition=2024` using `-C debuginfo=2` or
`-C opt-level=3`. Construct the bytes before spawning the worker. Use one fresh
process per trial and run `parse` on a thread with an explicit stack request.
Every level from zero through N succeeded at 2 MiB. Level N + 1 returned
`Exhausted`. A binary search in 16 KiB pages gave the same smallest passing
request at N and N + 1 in each row. This includes thread overhead. A 16 KiB
entry is the measurement floor.

| Pattern with N repetitions | Mode | N | Debug KiB | Optimized KiB |
|---|---|---:|---:|---:|
| Parentheses around `x` | TS | 7 | 32 | 16 |
| `f(` around `x` | TS | 9 | 48 | 16 |
| `f<T>(` around `x` | TS | 9 | 48 | 16 |
| `if(x)` before `x;` | TS | 55 | 80 | 32 |
| `T<` around `number` in `const x:number=y;` | TS | 29 | 96 | 16 |
| `<T,>(x:T)=>` before `x;` | TSX | 18 | 48 | 16 |
| `<A x={` around `x` with `}/>` closers | TSX | 6 | 48 | 16 |

Each expression ends in a semicolon. Remeasure after changing a recursive
cycle. These inputs establish a baseline for the initial depth budget.

### Failed attempts

In an isolated Rust copy, count pushes and capacity changes around each vector
push. Use a fresh TSX parser, parse the first identifier at zero and reset the
counters. The arena and trace each start with capacity four. Run the named
operation at byte one with budget 64. Every case returned `Miss` and restored
the live trace to exactly one token. The last column sums the new capacity
times element size at every growth, including reallocations. It measures
cumulative requests. It cannot determine peak resident memory or allocator calls.

| Attempt | Node pushes | New token slots | Trivia pushes | ID pushes | Bytes requested |
|---|---:|---:|---:|---:|---:|
| `call_head` on `f<T>;` | 2 | 3 | 0 | 1 | 32 |
| Same with 16 comma-separated types | 32 | 33 | 0 | 16 | 21,344 |
| Same with 256 | 512 | 513 | 0 | 256 | 363,104 |
| Same with 1,024 | 2,048 | 2,049 | 0 | 1,024 | 1,456,736 |
| `arrow_head` on `f<T,>(x:T) /*` | 6 | 9 | 1 | 2 | 2,336 |
| `parse_expression` on `x<A/>.x` | 7 | 6 | 0 | 0 | 1,408 |

Nodes, token slots, trivia items and IDs occupied 128, 48, 24 and 8 bytes
respectively. The largest call attempt left 2,049 nodes and 2,050 slots, each
vector with capacity 4,096. The temporary ID list was dropped. The JSX attempt
also overwrote two inactive token slots.

In a second copy, record each call to the 20 implemented parser rules by rule,
byte offset, mode and remaining depth. Fifteen cases covering type lists, generic
arrows, nested JSX and failed attempts made 1,651 calls. No key recurred within
a case. A control that ran `call_head` twice at the same position repeated both
`parse_type_arguments` and `parse_type`. These counts exclude scanners and
helpers. There is no evidence for a rule cache on these inputs.
