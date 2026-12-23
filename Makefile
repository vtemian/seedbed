export PATH := $(HOME)/.cargo/bin:$(PATH)

ORACLE_VERSION := $(shell cat tools/python-oracle-version)
LOCAL_PYTHON := $(wildcard .tools/python/cpython-$(ORACLE_VERSION)-*/bin/python3.14)
PYTHON := $(firstword $(LOCAL_PYTHON) python3.14)

PINNED := $(shell sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
AENEAS_TAG := nightly-2026.12.11-0a8562f
AENEAS := .tools/aeneas
GENERATED := crates/seedbed_python/src/lexer/xid.rs crates/seedbed_python/src/tree.rs \
	crates/seedbed_python/src/parser/dispatch.rs crates/seedbed_python/examples/tree/fields.rs \
	lean/Spec/Grammar.lean rattle/src/lexer/xid.rt rattle/src/tree.rt \
	rattle/src/parser/dispatch.rt rattle/examples/tree/fields.rt

.PHONY: check toolchain format clippy test core grammar generated tokens ast corpus-tokens corpus-ast release bench bench-baseline fmt generate tools translate verify

check: toolchain format clippy test core grammar generated tokens ast verify
	@echo "all checks passed"

toolchain:
	@test "$$(rustc --version | cut -d' ' -f2)" = "$(PINNED)" || { echo "rustc is not the pinned $(PINNED)"; exit 1; }

format:
	cargo fmt --all --check

clippy:
	cargo clippy --workspace --all-targets --all-features --locked --quiet -- -D warnings

test:
	cargo test --workspace --all-features --locked --quiet
	$(PYTHON) -m unittest discover -s tools/pgo
	$(PYTHON) -m unittest discover -s tools -p 'test_*.py'

core:
	$(PYTHON) tools/check_core.py

grammar:
	$(PYTHON) tools/check_grammar.py

generate:
	$(PYTHON) tools/gen_xid.py
	$(PYTHON) tools/gen_tree.py
	$(PYTHON) tools/gen_dispatch.py
	$(PYTHON) tools/gen_lean_grammar.py
	$(PYTHON) tools/gen_rattle.py

generated: generate
	$(PYTHON) tools/gen_parser_frames.py --check
	$(PYTHON) tools/gen_parser_sizes.py --check
	git diff --exit-code -- $(GENERATED)
	git ls-files --error-unmatch -- $(GENERATED)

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

release: toolchain
	$(PYTHON) tools/pgo/build.py

bench: release
	$(PYTHON) tools/bench.py --binary target/pgo/$$(rustc --print host-tuple)/release/examples/bench

bench-baseline:
	cargo build --quiet --release --locked --package seedbed_python --example bench
	$(PYTHON) tools/bench.py

fmt:
	cargo fmt --all

tools:
	tools/install_aeneas.sh $(AENEAS_TAG) $(AENEAS)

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
