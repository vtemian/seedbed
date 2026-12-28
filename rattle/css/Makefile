BAZEL ?= bazel
BAZEL_FLAGS ?=
BIN := ../bazel-bin/css

.PHONY: setup build check corpus bench

setup:
	npm ci --ignore-scripts --no-audit --no-fund

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //css:tokens //css:tree //css:bench

check: build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //css:unit --test_output=errors
	node oracle.mjs fixtures $(BIN)

corpus: check
	node oracle.mjs corpus $(BIN)

bench: build
	printf '%s\n' fixtures/*.css | $(BIN)/bench
