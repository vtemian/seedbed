export PATH := $(HOME)/.cargo/bin:$(PATH)

PYTHON := python3.14

PINNED := $(shell sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
AENEAS_TAG := nightly-2026.12.11-0a8562f
AENEAS := .tools/aeneas

.PHONY: check toolchain format clippy test core grammar generated tokens ast corpus-tokens corpus-ast release bench bench-baseline bench-compare rules rules-tools rules-corpus rules-graph rules-contracts bench-rules fmt generate tools translate verify
.PHONY: ts-tools ts-oracle

check: toolchain ts-oracle format clippy test core grammar generated tokens ast rules verify
	@echo "all checks passed"

toolchain:
	@test "$$(rustc --version | cut -d' ' -f2)" = "$(PINNED)" || { echo "rustc is not the pinned $(PINNED)"; exit 1; }

format:
	cargo fmt --all --check

clippy:
	cargo clippy --workspace --all-targets --all-features --locked --quiet -- -D warnings
	cargo clippy --workspace --lib --all-features --locked --quiet -- -D warnings \
		-D clippy::cognitive_complexity -D clippy::let_underscore_must_use -D clippy::map_err_ignore \
		-D clippy::or_fun_call -D clippy::string_add -D clippy::string_slice

test:
	cargo test --workspace --all-features --locked --quiet
	$(PYTHON) -m unittest discover -s tools/pgo
	PYTHONPATH=tools $(PYTHON) -m unittest discover -s tools/perf

core:
	$(PYTHON) tools/check_core.py

grammar:
	$(PYTHON) tools/check_grammar.py

generate:
	$(PYTHON) tools/gen_xid.py
	$(PYTHON) tools/gen_tree.py
	$(PYTHON) tools/gen_dispatch.py
	$(PYTHON) tools/gen_lean_grammar.py

generated: generate
	git diff --exit-code -- crates/seedbed_python/src/lexer/xid.rs crates/seedbed_python/src/tree.rs crates/seedbed_python/src/parser/dispatch.rs crates/seedbed_python/examples/tree/fields.rs crates/seedbed_python_ast/src/children.rs lean/Spec/Grammar.lean
	git ls-files --error-unmatch -- crates/seedbed_python/src/lexer/xid.rs crates/seedbed_python/src/tree.rs crates/seedbed_python/src/parser/dispatch.rs crates/seedbed_python/examples/tree/fields.rs crates/seedbed_python_ast/src/children.rs lean/Spec/Grammar.lean

tokens:
	cargo build --quiet --locked --package seedbed_python --example tokens
	$(PYTHON) tools/diff_tokens.py

ast:
	cargo build --quiet --locked --package seedbed_python --example tree
	$(PYTHON) tools/diff_ast.py $(if $(ONLY),--only $(ONLY))

corpus-tokens:
	cargo build --quiet --locked --package seedbed_python --example tokens
	$(PYTHON) tools/corpus_tokens.py

corpus-ast:
	cargo build --quiet --locked --package seedbed_python --example tree
	$(PYTHON) tools/corpus_ast.py

rules:
	cargo test --quiet --locked --package seedbed_rules
	cargo build --quiet --locked --package seedbed_cli --bin seedbed
	$(PYTHON) tools/rules/check_rules.py

rules-tools:
	$(PYTHON) -m venv --clear .tools/rules-venv
	.tools/rules-venv/bin/python -m pip install --quiet --disable-pip-version-check --require-hashes --only-binary :all: --requirement tools/rules/requirements.txt

rules-graph:
	cargo build --quiet --locked --package seedbed_project --example imports
	$(PYTHON) tools/rules/diff_graph.py

rules-contracts:
	cargo build --quiet --locked --package seedbed_cli --bin seedbed
	$(PYTHON) tools/rules/diff_contracts.py

rules-corpus: $(if $(ONLY),,rules-graph) $(if $(filter-out import-contracts,$(ONLY)),,rules-contracts)
	cargo build --quiet --locked --package seedbed_cli --bin seedbed --example corpus
	$(PYTHON) tools/rules/diff_house.py $(if $(ONLY),--only $(ONLY))
	cargo test --quiet --locked --package seedbed_python_ast --test reachable -- --ignored

release: toolchain
	$(PYTHON) tools/pgo/build.py

PGO_BENCH = target/pgo/$$(rustc --print host-tuple)/release/examples/bench

bench: release
	$(PYTHON) tools/bench.py --binary "$(PGO_BENCH)"

bench-compare: toolchain
	@test -f "$(BASELINE)" && test -x "$(BASELINE)" || { echo "set BASELINE to the reference bench executable"; exit 1; }
	@test ! "$(BASELINE)" -ef "$(PGO_BENCH)" || { echo "save the baseline outside the candidate build"; exit 1; }
	$(MAKE) release
	PYTHONPATH=tools $(PYTHON) tools/perf/compare.py "$(BASELINE)" "$(PGO_BENCH)" $(if $(filter 1,$(DHAT)),--dhat)

bench-baseline:
	cargo build --quiet --release --locked --package seedbed_python --example bench
	$(PYTHON) tools/bench.py

bench-rules:
	cargo build --quiet --release --locked --package seedbed_cli --bin seedbed
	$(PYTHON) tools/rules/bench.py

fmt:
	cargo fmt --all

tools:
	tools/install_aeneas.sh $(AENEAS_TAG) $(AENEAS)

ts-tools:
	cd tools/typescript && npm ci --ignore-scripts --no-audit --no-fund --engine-strict

ts-oracle:
	@test -f tools/typescript/node_modules/typescript/lib/typescript.js || { echo "run make ts-tools first"; exit 1; }
	node tools/typescript/probes.mjs

translate: tools
	cd crates/seedbed_python && ../../$(AENEAS)/charon cargo --preset=aeneas --dest-file ../../lean/llbc/seedbed_python.llbc
	rm -rf lean/SeedbedPython
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_python.llbc -dest lean/SeedbedPython -split-files -loops-to-rec -max-heartbeats 3000000

verify: translate
	git diff --exit-code -- lean/SeedbedPython
	test -z "$$(git ls-files --others --exclude-standard -- lean/SeedbedPython)"
	! grep -rnE '\b(sorry|axiom|admit|native_decide)\b' lean/Proofs lean/Spec lean/SeedbedPython
	! grep -rnE '\bomega\b|set_option|--|/-' lean/Proofs lean/Spec
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail
