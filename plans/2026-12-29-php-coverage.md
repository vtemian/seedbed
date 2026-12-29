# PHP 8.5.3 coverage

[Roadmap](2026-12-29-php-rust-lean.md) · [Lean specification](../lean/Spec/PHP)

| Area | Specified | Rust | Proved | Tested |
| --- | --- | --- | --- | --- |
| Byte access | Optional byte at a zero-based offset | `read_byte` | [Exact result for every slice and offset](../lean/Proofs/PHP/Source.lean) | All 256 bytes, empty input, EOF and maximum offset |
| Closing tags | `?>` followed by at most one CRLF, CR or LF | `closing_width` | [Exact lookahead, newline width, tag width and progress](../lean/Proofs/PHP/Boundaries.lean) | All two-byte inputs and all two-byte suffixes, truncated input and maximum offset |
| Opening tags | Long and echo openings, short tags off | `opening` | [Exact kind, width, separator and progress](../lean/Proofs/PHP/Opening.lean) | All eight capitalizations, all separator bytes, truncations, echo and short tags |
| HTML | Longest prefix without an opening | Open | HTML stops at the first opener or EOF, within bounds | Lean boundary examples |
| Initial scanner | Whitespace, echo, single digits, plus, star, semicolon, EOF | Open | Termination by suffix length and exact mixed token example | 500 PHP raw streams |
| Initial grammar | HTML, empty and echo statements, left associative sums and products | Open | Two mixed files, chained addition and no derivation for an empty echo | Parsed token comparisons and 16 operator trees |
| Full scanner, grammar and checks | Open | Open | Open | Open |

`Initial.derives` equates the complete projected stream, including EOF, to a typed tree's
terminals. Products can occur inside sums. A sum cannot be a product operand.
A literal semicolon before a closing tag leaves an empty statement. A closing tag
immediately after the expression terminates the echo. A scanner result of `none`
means the input is outside this fragment. It makes no claim about PHP rejection.

On Linux ARM64, Lean 4.36.0 checked [the examples](../lean/Spec/PHP/Examples.lean).
An additional one-off probe compared Lean directly with PHP 8.5.3 on the four files,
all 256 single-byte suffixes of `<?php` and 240 mixed inputs crossing eight cases of
the long tag with five whitespace endings and six closing tag suffixes. With short
tags disabled, `token_get_all` agreed on all 500 raw streams and all 499 successful
`TOKEN_PARSE` streams, including kinds and byte spans. `<?=?>` raised an unexpected
semicolon on line one. PHP omits the synthetic EOF. Neither mode provides the syntax tree.

The Rust closing-tag test checks each possible byte pair both as the entire input
and after a closing tag at a nonzero offset. A separate PHP 8.5.3 probe checked the
same expected closing width after `<?=1?>` with all 65,536 suffixes in both modes.
The progress theorem gives a lower bound of two and an end within the original slice.

With a leading zero byte in HTML, a PHP 8.5.3 probe checked 2,064 long tag cases
in both modes. Each capitalization was followed by EOF, a final CR or one of all
256 bytes followed by LF. The echo tag in `x<?= 0?>` left the space for the next
token. The Rust tests check these boundaries at an offset and include near misses.

A separate probe replayed the GNU Bison 3.8.2 XML automaton for the pinned grammar
on all 16 ways to put `+` and `*` between five digits in an echo tag. Lean checked each
resulting tree against `Initial.derives`. These examples leave the general LR proof open.

`make translate-php` extracts [the Rust crate](../crates/seedbed_php) with Charon and
generates [its Lean model](../lean/SeedbedPHP) with Aeneas. `make verify-php` checks
translation drift and builds the model, specification and proofs. Production coverage,
exact diagnostics, PHPT and project comparisons, scanner and parser proofs and measurements
remain open.

## Reference inputs

SHA-256 of the original [PHP 8.5.3](https://www.php.net/releases/index.php?json&version=8.5.3) sources

| Input | SHA-256 |
| --- | --- |
| [Scanner](https://github.com/php/php-src/blob/php-8.5.3/Zend/zend_language_scanner.l) | `5e178b9e0a4f865a423a098ac97ba5fc04ef2f68503382e18599d89d9ad8d15b` |
| [Grammar](https://github.com/php/php-src/blob/php-8.5.3/Zend/zend_language_parser.y) | `f108f2c2ff4c98c68b6478e7fbdebc16d8afb8bbbc3ae6079e5b285b448dac0c` |
| [Tokenizer](https://github.com/php/php-src/blob/php-8.5.3/ext/tokenizer/tokenizer.c) | `ed13631de3ab7a43d9f62abfdb9f9729ba01cdbfad610f74d5c5853125bf5460` |
