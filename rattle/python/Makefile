export PATH := $(HOME)/.cargo/bin:$(PATH)

PYTHON := python3.14
BAZEL := bazel
BAZEL_FLAGS :=
BIN := ../bazel-bin/python
RATTLE ?= ../../.tools/rattle
PROOFS ?= ../../.tools/rattle-verification
JOBS ?= 1
COUNTER_TREE ?=
COVERAGE ?= $(if $(strip $(COUNTER_TREE)),98,70)
TRAIN_REPETITIONS ?= 0
COUNTER_BIN ?= $(COUNTER_TREE)/build/marks/rattle
PORT = JOBS="$(JOBS)" $(PYTHON) ../../tools/port_proofs.py --rattle "$(RATTLE)"

.PHONY: check generated build test fixtures corpus whole train calls bench verify verify-native verify-standard

check: generated verify-native fixtures

verify-native: test
	$(BAZEL) build $(BAZEL_FLAGS) //python/obligations:python_obligations

verify:
	mkdir "$(PROOFS)"
	$(PYTHON) ../../tools/port_reference.py prepare "$(PROOFS)/standard"
	$(PORT) dump "$(PROOFS)/packed"
	$(PORT) check "$(PROOFS)/packed" "$(PROOFS)/packed-result"
	$(MAKE) -C "$(PROOFS)/standard" ts-tools
	$(MAKE) -C "$(PROOFS)/standard/rattle/python" verify-standard \
		RATTLE="$(abspath $(RATTLE))" PROOFS="$(abspath $(PROOFS))"
	$(PYTHON) ../../tools/port_reference.py compare "$(PROOFS)"

verify-standard:
	$(PORT) dump "$(PROOFS)/reference"
	$(PORT) check "$(PROOFS)/reference" "$(PROOFS)/reference-result"
	$(PORT) dump "$(PROOFS)/implementation" --implementation
	$(PORT) check "$(PROOFS)/implementation" "$(PROOFS)/implementation-result" \
		--against "$(PROOFS)/reference-result"
	$(PYTHON) ../../tools/native_model.py "$(PROOFS)/implementation" "$(PROOFS)/implementation-result" \
		--rattle "$(RATTLE)" --jobs "$(JOBS)"
	$(PORT) dump "$(PROOFS)/shared" --module TextEq --module Transport
	$(PORT) check "$(PROOFS)/shared" "$(PROOFS)/shared-result"
	$(PYTHON) ../../tools/compare_lean.py "$(PROOFS)/reference" "$(PROOFS)/implementation"
	$(PYTHON) ../../tools/compare_proofs.py "$(PROOFS)/reference-result/out/draft" \
		"$(PROOFS)/implementation-result/out/draft"
	$(PORT) dump "$(PROOFS)/native" --native
	$(PORT) check "$(PROOFS)/native" "$(PROOFS)/native-result" --link
	$(PYTHON) ../../tools/port_runtime.py "$(PROOFS)/implementation/implementation" \
		--compare --rattle "$(RATTLE)" --jobs "$(JOBS)"

generated:
	$(PYTHON) ../../tools/gen_rattle.py --check

build:
	$(BAZEL) build $(BAZEL_FLAGS) :tokens :tree :bench

test:
	$(BAZEL) test $(BAZEL_FLAGS) --test_output=errors :unit :rules :project_batches :tree_reuse :token_batches

fixtures: build
	$(BAZEL) build $(BAZEL_FLAGS) :projects
	$(PYTHON) ../../tools/perf/check_batches.py $(BIN)/projects
	$(MAKE) -C ../.. tokens ast ONLY=
	cargo build --quiet --locked --package seedbed_python --example bench
	$(PYTHON) ../../tools/diff_rattle.py

corpus: build
	cargo build --quiet --locked --package seedbed_python --examples
	$(PYTHON) ../../tools/diff_rattle.py --corpus

train: generated
	$(BAZEL) build $(BAZEL_FLAGS) :bench.whole
	$(PYTHON) ../../tools/pgo/rattle.py $(BIN)/bench.whole hot.txt --coverage "$(COVERAGE)" --repetitions "$(TRAIN_REPETITIONS)"
ifneq ($(strip $(COUNTER_TREE)),)
	$(PYTHON) ../../tools/pgo/rattle_blocks.py hot.txt "$(COUNTER_TREE)" "$(COUNTER_BIN)" --repetitions "$(TRAIN_REPETITIONS)"
endif

calls: train

whole calls: generated
	$(BAZEL) build $(BAZEL_FLAGS) :tokens.$@ :tree.$@ :bench.$@ :projects.$@
	$(PYTHON) ../../tools/perf/check_batches.py $(BIN)/projects.$@
	cargo build --quiet --locked --package seedbed_python --examples
	$(PYTHON) ../../tools/diff_rattle.py --$@
	$(PYTHON) ../../tools/diff_rattle.py --$@ --corpus

bench: build
	cargo build --quiet --release --locked --package seedbed_python --example bench
	$(PYTHON) ../../tools/bench_rattle.py
