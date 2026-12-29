# PHP in Rattle

`seedbed_php` reads PHP 8.5.3 source bytes, including files that mix PHP and
HTML. Both executables run on x86-64 Linux with AVX2. They use Rattle's
standard library and the committed tables. PHP and Bison are build-time
comparison and generation tools. Use trusted inputs only.

AnTT proves termination and exact results for the tokenizer and parser.
For every byte string, the tokenizer returns a proposed stream if and only
if the [lexical grammar](specs/Tokens.antt) derives it. The same holds for
the parser and the [operational grammar](specs/Program.antt), including
every syntax row or the first diagnostic. The parser has no fixed nesting limit.

## Build

[Bootstrap Rattle](../README.md#build), then run from the repository root.

```sh
make -C rattle/php build
printf '%s\n' '<?php echo 1 + 2 * 3;' > /tmp/example.php
rattle/bazel-bin/php/tokens /tmp/example.php
rattle/bazel-bin/php/tree /tmp/example.php
```

Set `BAZEL_FLAGS=--override_module=rattle=/path/to/checkout/rattle` to use
another checkout of the pinned compiler.

## Library and output

- `tokenize(source)` returns raw tokens, including HTML, tags, whitespace,
  comments and EOF. Rows contain the PHP kind, start and exclusive end in
  bytes. Single characters use their byte values. EOF has kind 0. The
  library also flags invalid literals and unterminated comments.
- `parse(source)` returns a postorder syntax tree or a diagnostic. Each row
  contains the kind, start, exclusive end and zero-based index of the first
  row in the subtree. Terminals retain their raw token kinds. A reduction
  has kind `512 + rule` from [productions.tsv](productions.tsv). Empty
  productions start and end at the preceding symbol's end. The file root
  (513) spans the entire source, including leading and trailing trivia.
- The parser starts in HTML mode with short tags disabled. It skips regular
  opening tags, comments and whitespace, reads `<?=` as echo and `?>` as
  a semicolon, and leaves the payload of `__halt_compiler();` opaque.
  A syntax refusal prints `error KIND BYTE` and exits with status 1.
  Missing or unreadable input exits with status 2.

The tools call `tokenize_checked` and `parse_checked`. Their validators
`check_tokens` and `check` decide [Stream and File](specs/Lib.antt).
AnTT proves that raw outputs already meet these checks. The checked
tokenizer always returns `Some` of the raw tokens. Both parsers return
the same rows or the same diagnostic.

## Proof scope

[Tokens.Scan](specs/Tokens.antt) derives the stream from successive
[scanner steps](specs/Scanner.antt). It tracks HTML and PHP modes, property
names, quoted strings, interpolation, heredocs and the halt payload.
Equality includes each invalid flag. [Coverage.Full](specs/Coverage.antt)
requires contiguous byte ranges from zero to a single final EOF and keeps
terminal kinds below 512.

[Program.Parse](specs/Program.antt) starts with that scan and a stack
containing state zero. A [finite derivation](specs/Path.antt) records
each skip, shift, reduction and refusal according to the
[LR grammar](specs/Machine.antt), including [reduction checks](specs/Actions.antt).
The proof gives a derivation for the actual result and proves any other
derivation has the same result. [Checked.Read](specs/Checked.antt) adds
the file check.

Both parser entry points carry the [History.Verified](specs/History.antt)
postcondition. It combines agreement in both directions with the raw and
checked grammars, the full scan, and the [recursive tree](specs/Forest.antt).
Success encodes a unique accepted tree. Every subtree is in bounds, each
terminal is a leaf, and each reduction has the arity of its production.
The enclosing file row covers the source and ends its children with EOF.
A diagnostic rules out every accepted tree.

The [loop measure](specs/Machine.antt) is 40 times the number of unconsumed
tokens plus three times the stack length plus the height of the top state.
[Rank](specs/Rank.antt) checks the generated certificate against the actual
tables, including all 11,318 packed cells. A shift increases the stack
term by at most 39 and consumes a token. A successful reduction strictly
decreases the stack term, including for empty productions.

Run `make -C rattle/php coverage` to audit totality and postconditions on
all 118 library functions and the unconditional contracts of the six public
entry points. This source check runs as part of `check`. The Rattle build
checks the AnTT proofs against the functions. The I/O drivers are outside
the library termination claim. The proof uses the committed grammar tables
and Rattle's [machine assumptions](../README.md). Bison, the generator
and the PHP C implementation are outside the proof. The comparisons below
test agreement with PHP.

## Compare with PHP

Use Python 3 and a 64-bit PHP 8.5.3 CLI with the tokenizer enabled. Set
`PHP=/path/to/php` if necessary. From the repository root run

```sh
make -C rattle/php check
make -C rattle/php corpus PHP_TESTS=/path/to/php-8.5.3/Zend/tests
```

`check` runs the Rattle tests and 22 focused cases. The corpus adds the
`--FILE--` sections up to 32,000 bytes in 5,273 upstream PHPT files.
[oracle.php](oracle.php) calls `token_get_all` with and without `TOKEN_PARSE`
without executing samples. [compare.py](compare.py) compares token kinds,
byte ranges and acceptance. It checks each accepted tree's terminals,
production arity, nonterminal children and subtree bounds. On rejection it
checks that the diagnostic points at a real token. PHP compiler checks,
runtime behavior and diagnostic wording are outside this comparison.

## Regenerate

The grammar and token numbers come from
[PHP 8.5.3](https://github.com/php/php-src/blob/php-8.5.3/Zend/zend_language_parser.y).
To reproduce the committed tables, use Python 3 and GNU Bison 3.8.2 from this directory.

```sh
curl -fsSL https://raw.githubusercontent.com/php/php-src/php-8.5.3/Zend/zend_language_parser.y -o /tmp/zend_language_parser.y
make generated GRAMMAR=/tmp/zend_language_parser.y
```

Use `make generate` with the same argument to rewrite them. The generator
checks the grammar digest and compares the packed tables with Bison's XML
report. It checks all 1,205 states against 185 terminal columns, all 5,776
reported gotos, 413 token translations, the accepting state and the left
side and arity of all 635 productions.
[productions.tsv](productions.tsv) indexes reductions by their one-based table
number, including the artificial accept rule. The right side lists the children
in source order. The tables encode syntax, precedence and associativity. They
exclude PHP's C actions.

This product includes the Zend Engine, freely available at http://www.zend.com
([license](ZEND-LICENSE)).
