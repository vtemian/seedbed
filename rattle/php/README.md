# PHP in Rattle

`seedbed_php` reads PHP 8.5.3 source bytes, including files that mix PHP and
HTML. Both executables run on x86-64 Linux with AVX2. They use Rattle's
standard library and the committed tables. PHP and Bison are build-time
comparison and generation tools. Use trusted inputs only.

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

The tools call `tokenize_checked` and `parse_checked`. AnTT proves the total
validators `check_tokens` and `check` decide [Stream and File](specs/Lib.antt).
Successful checked results have contiguous token coverage or in-bounds
postorder subtrees with a [unique recursive layout](specs/Forest.antt),
respectively, and EOF at the source length. These are structural contracts.
Agreement with the PHP scanner and syntax rules is tested empirically.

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

Use `make generate` with the same argument to rewrite them. The generator verifies
the grammar digest and cross-checks each reduction against Bison's XML report.
[productions.tsv](productions.tsv) indexes reductions by their one-based table
number, including the artificial accept rule. The right side lists the children
in source order. The tables encode syntax, precedence and associativity. They
exclude PHP's C actions.

This product includes the Zend Engine, freely available at http://www.zend.com
([license](ZEND-LICENSE)).
