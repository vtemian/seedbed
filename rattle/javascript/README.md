# JavaScript in Rattle

`seedbed_javascript` reads UTF-8 JavaScript and JSX on x86-64 Linux with AVX2.
Use trusted inputs only. The binaries run without Node or the TypeScript compiler.

## Build

[Bootstrap Rattle](../README.md#build), then run these commands from the repository root.

```sh
make -C rattle/javascript setup
make -C rattle/javascript check
make -C rattle/javascript corpus
make -C rattle/javascript bench
rattle/bazel-bin/javascript/tokens example.js
rattle/bazel-bin/javascript/tree example.js
```

Setup installs the shared, pinned TypeScript 5.9.3 oracle and RxJS 7.8.2 corpus.
Set `BAZEL_FLAGS=--override_module=rattle=/path/to/checkout/rattle` if needed.
The comparisons check each token, postorder row and first diagnostic.
For malformed JavaScript the reference uses the first parser error. For
example, `function f( {` fails at EOF. The compiler's JavaScript checks
run on recovered trees and can report a missing body first. We compare
those checks only after a clean parse, as in `function f();`.
The benchmark verifies file sizes and token and node counts before reporting times.

## Optimization profile

The O3 binaries use [profile.txt](profile.txt) for inlining and basic block
layout. Rattle still checks the same theorems with optimization fallback
disabled. A library client can pass the profile to its own O3 binary.
The counts come from tokenizing and parsing TypeScript 5.9.3's `_tsc.js`.
The RxJS benchmark files are separate.

To refresh the counts after a substantial parser change, run the following
on x86-64 Linux after setup and a build. Set `RUN_UNDER` to an absolute
sandbox launcher that runs a command in the current directory with only
read and execute access there. Preserve standard input and output. Use an
executable temporary filesystem. Run the entire procedure in isolation.

```sh
cd rattle/javascript
bash profile.sh ../../.tools/rattle ../bazel-bin/external/rattle+ >profile.new &&
    mv profile.new profile.txt
make corpus
```

The first argument names the pinned Rattle checkout. The second contains
`rattle` and the standard library interfaces under `library/`. A third
argument can override the bootstrap's generated ABI table source.
The script applies Rattle's counting patch in a temporary directory.
Its unproved training compiler first counts calls and then counts blocks
after inlining. Only the resulting text file enters the regular build.

## Library

- `tokenize(source)` returns raw tokens including comments, whitespace and EOF.
  Each printed row contains the kind, start and exclusive end in UTF-8 bytes.
  The parser rescans regular expressions, templates and JSX in context.
- `parse(source, jsx)` returns postorder nodes or a diagnostic.
  `parse_checked(source, jsx)` also validates the tree with `check`.
  The tree tool enables JSX for JS, MJS, CJS and JSX as the oracle does.
  Use `false` for the library's JSX flag to disable JSX.
- Tree rows contain the kind, compiler start, exclusive end and zero-based
  index of the first row in the subtree. The final row is the source file.
  A refusal prints `error CODE BYTE` and exits with status 1. Missing or
  unreadable input exits with status 2.
- `parse_raw` and `parse_raw_checked` expose the grammar before
  `syntax_issue` rejects TypeScript constructs such as annotations,
  type-only imports and non-null assertions.

The [shared grammar](../typescript/specs/FileRules.antt) carries JavaScript
mode through lookahead and top-level await reparsing. In `f<T>(x)` the angles
are comparison operators. JSX opening tags cannot take type arguments.
The shared scanner and parser retain their AnTT contracts. The raw entry
points have exact result contracts at the parser's depth limit of 256.
AnTT checks termination and proves that a successful JavaScript result
has the corresponding raw derivation. Agreement of the extra syntax
diagnostics with the compiler is tested on examples. These tools do not
perform name resolution, type checking or every ECMAScript early error check.
