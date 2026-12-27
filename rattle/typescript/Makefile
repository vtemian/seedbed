BAZEL ?= bazel
BAZEL_FLAGS ?=
BIN := ../bazel-bin/typescript

.PHONY: setup build generated coverage check syntax-reference corpus bench

setup:
	npm ci --ignore-scripts --no-audit --no-fund

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //typescript:tokens //typescript:tree //typescript:bench

generated:
	node generate.mjs --check
	node termination.mjs --check

coverage:
	node --check oracle.mjs
	node --check syntax.mjs
	node --test rules.test.mjs
	node coverage.mjs

check: generated coverage build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //typescript:unit
	node oracle.mjs tokens fixtures $(BIN)/tokens
	node oracle.mjs tree fixtures $(BIN)/tree
	node syntax.mjs $(BIN)/tree

syntax-reference: build
	node syntax.mjs --reference | node syntax.mjs $(BIN)/tree --stdin

corpus: check
	node oracle.mjs tokens corpus $(BIN)/tokens
	node oracle.mjs tree corpus $(BIN)/tree
	node oracle.mjs tokens deletions $(BIN)/tokens
	node oracle.mjs tree deletions $(BIN)/tree

bench: build
	node bench.mjs $(BIN)/bench
