# PHP in Rattle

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
