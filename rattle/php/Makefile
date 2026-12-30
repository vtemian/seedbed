GRAMMAR ?= zend_language_parser.y

.PHONY: generate generated

generate:
	python3 generate.py "$(GRAMMAR)"

generated:
	python3 generate.py --check "$(GRAMMAR)"

BAZEL ?= bazel
BAZEL_FLAGS ?=

PHP ?= php
ORACLE = "$(PHP)" -n -d short_open_tag=0 -d error_reporting=E_ERROR -d display_errors=stderr oracle.php

.PHONY: build coverage check corpus

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //php:tokens //php:tree

coverage:
	python3 -B -m unittest test_contracts
	python3 check_contracts.py

check: coverage build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //php:unit
	$(ORACLE) | python3 compare.py ../bazel-bin/php

corpus: check
	test -n "$(PHP_TESTS)"
	$(ORACLE) "$(PHP_TESTS)" | python3 compare.py ../bazel-bin/php
