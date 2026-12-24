export PATH := $(HOME)/.cargo/bin:$(PATH)

PYTHON := python3.14
BAZEL := bazel
BAZEL_FLAGS :=

.PHONY: check generated build test fixtures corpus bench

check: generated test fixtures

generated:
	$(PYTHON) ../tools/gen_rattle.py --check

build:
	$(BAZEL) build $(BAZEL_FLAGS) :tokens :tree :bench

test:
	$(BAZEL) test $(BAZEL_FLAGS) --test_output=errors :unit :rules

fixtures: build
	$(MAKE) -C .. tokens ast ONLY=
	cargo build --quiet --locked --package seedbed_python --example bench
	$(PYTHON) ../tools/diff_rattle.py

corpus: build
	cargo build --quiet --locked --package seedbed_python --examples
	$(PYTHON) ../tools/diff_rattle.py --corpus

bench: build
	cargo build --quiet --release --locked --package seedbed_python --example bench
	$(PYTHON) ../tools/bench_rattle.py
