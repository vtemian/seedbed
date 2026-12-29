BAZEL ?= bazel
BAZEL_FLAGS ?=
BIN := ../bazel-bin/rust
PYTHON ?= python3

.PHONY: build generated check boundaries

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //rust:tokens //rust:tree

generated:
	$(PYTHON) generate.py --check
	$(PYTHON) termination.py --check
	node unicode.mjs --check

check: generated build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //rust:unit
	$(PYTHON) oracle.py $(BIN)/tokens $(BIN)/tree
	$(MAKE) boundaries

boundaries:
	$(PYTHON) grammar.py $(BIN)/tree
