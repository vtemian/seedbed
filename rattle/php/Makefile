GRAMMAR ?= zend_language_parser.y

.PHONY: generate generated

generate:
	python3 generate.py "$(GRAMMAR)"

generated:
	python3 generate.py --check "$(GRAMMAR)"

BAZEL ?= bazel
BAZEL_FLAGS ?=

.PHONY: build check

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //php:tokens //php:tree

check: build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //php:unit
