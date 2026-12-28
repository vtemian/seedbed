BAZEL ?= bazel
BAZEL_FLAGS ?=
BIN := ../bazel-bin/javascript

.PHONY: setup build check corpus bench

setup:
	$(MAKE) -C ../typescript setup

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //javascript:tokens //javascript:tree //javascript:bench

check: build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //javascript:unit
	node compare.mjs fixtures $(BIN)

corpus: check
	node compare.mjs corpus $(BIN)

bench: build
	node compare.mjs bench $(BIN)
