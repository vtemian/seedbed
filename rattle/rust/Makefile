BAZEL ?= bazel
BAZEL_FLAGS ?=
BIN := ../bazel-bin/rust
PYTHON ?= python3
ANTT_STD ?= ../../.tools/rattle/antt/lib

.PHONY: build generated check boundaries conditions delimiters modules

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

conditions:
	$(PYTHON) conditions.py $(BIN)/tree "$(ANTT_STD)"

delimiters:
	$(PYTHON) delimiters.py $(BIN)/tokens $(BIN)/tree "$(ANTT_STD)"

modules:
	$(PYTHON) modules.py $(BIN)/tokens $(BIN)/tree "$(ANTT_STD)"
