# PHP 8.5.3 grammar inventory

This product includes the Zend Engine, freely available at http://www.zend.com

[NOTICE](NOTICE) contains the original grammar notice and Zend Engine License 2.00.
The inventory comes from [zend_language_parser.y](https://github.com/php/php-src/blob/php-8.5.3/Zend/zend_language_parser.y)
in [php-8.5.3.tar.xz](https://www.php.net/distributions/php-8.5.3.tar.xz), SHA-256
`ce65725b8af07356b69a6046d21487040b11f2acfde786de38b2bfb712c36eb9`.

With GNU Bison 3.8.2 on PATH, run `make php-reference PHP_SOURCE=/path/to/php-8.5.3`
to compare or `make php-inventory PHP_SOURCE=/path/to/php-8.5.3` to regenerate.
[The generator](../../../tools/php/inventory.py) pins both source files and
checks the XML against the generated token translation, rule heads and lengths.
It discards the C parser. Ordinary verification checks the pinned snapshots offline.

The reference comparison also builds the Lean grammar and checks its answers
against the fresh XML report in the Lean kernel. It covers every rule,
priority slot, external number through 412 and reported conflict resolution.
Unassigned numbers have no grammar terminal and map to the invalid slot in
the C table. This comparison assumes Bison's set of conflicts.

In [symbols.tsv](symbols.tsv), `id` is the internal symbol number and `token` is
the external token number. The XML omits the reserved invalid token at slot 2.
Quoted aliases in `display` are literal text. Split columns on tabs without CSV
unquoting. A dash denotes an absent value.

In [productions.tsv](productions.tsv), `rule` is the zero-based XML number,
`table` the one-based C table index and `line` the original grammar line.
The artificial accept rule has index 1. Right-hand sides use space-separated
symbol names or `%empty`. The eleven midrule actions have their own empty
rules. `percent_prec` records explicit precedence overrides. The ordinary
precedence source is the rightmost terminal, even when it has no precedence.
