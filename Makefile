export PATH := $(HOME)/.cargo/bin:$(PATH)

PINNED := $(shell sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)

.PHONY: check toolchain format clippy test core tokens fmt

check: toolchain format clippy test core tokens
	@echo "all checks passed"

toolchain:
	@test "$$(rustc --version | cut -d' ' -f2)" = "$(PINNED)" || { echo "rustc is not the pinned $(PINNED)"; exit 1; }

format:
	cargo fmt --all --check

clippy:
	cargo clippy --workspace --all-targets --all-features --locked --quiet -- -D warnings

test:
	cargo test --workspace --all-features --locked --quiet

core:
	python3 tools/check_core.py

tokens:
	cargo build --quiet --locked --package seedbed_python --example tokens
	python3 tools/diff_tokens.py

fmt:
	cargo fmt --all
